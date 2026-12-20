"""Generate a bilingual, self-contained reader from the two Lean dependency tables."""
from pathlib import Path
import argparse
from html import escape
import json
import re

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
HERE = Path(__file__).resolve().parent
PREFIX = "GoldbachReview."
DECL = re.compile(r"(?m)^(?:noncomputable )?(theorem|lemma|structure|def|abbrev) ([^ \n({]+)")


def walk(keys, graph, stop=None):
    seen, found, todo = set(), set(), list(keys)
    while todo:
        key = todo.pop()
        if key in seen:
            continue
        seen.add(key)
        if stop and key in stop:
            found.add(key)
        else:
            todo.extend(graph[key])
    return found if stop else seen


def edition(folder, graphfile, count):
    graph = {}
    for line in graphfile.read_text(encoding="utf-8").splitlines():
        name, *deps = line.split("\t")
        graph[name] = set(filter(None, deps))
    live = walk([PREFIX + "improved_distribution"], graph)
    rows = {}
    # pathlib orders mixed-case filenames differently on POSIX and Windows.
    for file in sorted((LEAN / folder).glob("*.lean"), key=lambda path: path.name.casefold()):
        if file.stem in {"Audit", "Dependencies", "Check"}:
            continue
        src = file.read_text(encoding="utf-8")
        lines = src.splitlines()
        for m in DECL.finditer(src):
            key = m[2]
            if key in rows or PREFIX + key not in graph:
                raise ValueError(f"Unexpected declaration {key} in {file}")
            i = src.count("\n", 0, m.start())
            j = i + 1
            while j < len(lines) and (not lines[j] or lines[j][0].isspace()):
                j += 1
            a = i
            while a and lines[a-1].startswith(("omit ", "set_option ")) and lines[a-1].endswith(" in"):
                a -= 1
            if a and lines[a-1].endswith("-/"):
                while a:
                    a -= 1
                    if lines[a].startswith("/-"):
                        break
            rows[key] = dict(file=file.stem, line=i+1, start=a+1, kind=m[1],
                             code="\n".join(lines[a:j]).rstrip(), live=PREFIX+key in live)
    seen = {PREFIX + name for name in rows}
    for key, row in rows.items():
        deps = walk(graph[PREFIX+key], graph, seen)
        row["deps"] = sorted(d.removeprefix(PREFIX) for d in deps if d != PREFIX+key)
    thms = [x for x in rows.values() if x["kind"] in ("theorem", "lemma")]
    if len(thms) != count:
        raise ValueError(f"Inventory mismatch: {len(thms)}")
    print(folder, len(rows), "declarations,", len(thms), "theorems/lemmas,",
          sum(x["live"] for x in thms), "in improved_distribution")
    return rows


def generate(graphs):
    full = edition("Goldbach", graphs / "uses.tsv", 1376)
    reading = edition("Reading", graphs / "core.tsv", 1291)
    if not reading.keys() <= full.keys():
        raise ValueError("Edition mismatch")
    chap = (HERE / "chapters.txt").read_text(encoding="utf-8").splitlines()
    titles = {}
    for file in sorted((LEAN / "Reading").glob("G*.lean"), key=lambda path: path.name.casefold()):
        no = int(file.stem[1:3])
        zh = re.search(r"(?m)^.*?# \d\d\s+([^\n]+)", file.read_text(encoding="utf-8"))
        if not zh:
            raise ValueError(file)
        titles[file.stem] = [chap[no-1], zh[1]]
    if len(titles) != len(chap) or len(titles) != 29:
        raise ValueError("Missing chapter")
    eqs, lines = [], []
    tex = (ROOT / "paper/main.tex").read_text(encoding="utf-8")
    labels = re.findall(r"\\begin\{equation\}\\label\{eq:([^}]+)\}", tex)
    def links(names, items, folder):
        result = []
        for name in names:
            item = items[name]
            src = "../lean/" + folder + "/" + item["file"] + ".lean#L" + str(item["line"])
            result.append(f"[{name}]({src})")
        return " · ".join(result)

    roles = {"Statement": "定理", "Equivalent": "等价表述",
             "Sufficient bound": "充分估计", "Ingredient": "证明步骤"}
    for row in (HERE / "equations.txt").read_text(encoding="utf-8").splitlines():
        no, page, label, role, english, chinese, keys, chapters, note, cn = row.split("|")
        names, short = keys.split(), chapters.split()
        if (int(no) != len(eqs)+1 or labels[int(no)-1] != label or not 1 <= int(page) <= 20
                or not all([english, chinese, names, short, note, cn]) or role not in roles):
            raise ValueError(row)
        if len(set(names)) != len(names) or len(set(short)) != len(short):
            raise ValueError("Repeated declaration in equation " + no)
        if not set(short) <= set(names) or not all(reading[k]["live"] and full[k]["live"] for k in short):
            raise ValueError("Reading links must be dependencies of both proofs: " + no)
        body = links(names, full, "Goldbach")
        compact = links(short, reading, "Reading")
        lines.append(f"| [({no})](../paper/main.pdf#page={page}) · {english} | {role} | "
                     f"{body} | {compact} | {note} |")
        eqs.append(dict(title=[english, chinese], note=[note, cn], page=int(page),
                        role=[role, roles[role]], full=names, reading=short))
    if len(labels) != 24 or len(eqs) != 24:
        raise ValueError("Expected all numbered equations")
    obj = dict(full=full, reading=reading, titles=titles, eqs=eqs)
    data = json.dumps(obj, ensure_ascii=False, separators=(",", ":")).replace("<", r"\u003c")
    licence = escape((ROOT / "LICENSE").read_text(encoding="utf-8"))
    template = (HERE / "reader.html").read_text(encoding="utf-8")
    html = template.replace("__LICENCE__", licence).replace("__DATA__", data)
    md = (HERE / "theorem-map.md.in").read_text(encoding="utf-8").replace("__TABLE__", "\n".join(lines))
    return {"index.html": html, "theorem-map.md": md}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--graphs", type=Path, default=LEAN / ".lake")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    for name, content in generate(args.graphs).items():
        file = ROOT / "docs" / name
        data = content.encode("utf-8")
        if args.check:
            if file.read_bytes() != data:
                raise ValueError(f"Stale reader or mapping: {file}")
            print("MATCH", name)
        else:
            file.write_bytes(data)
            print("WROTE", name)


if __name__ == "__main__":
    main()
