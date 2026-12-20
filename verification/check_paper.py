"""Optional PDF checks for Rui Zhao's fifth revision. Requires pypdf."""
import argparse
from pathlib import Path
import re
from pypdf import PdfReader


ROOT = Path(__file__).resolve().parents[1]


def require(check, message):
    if not check:
        raise ValueError(message)


def inspect(pdf):
    doc = PdfReader(str(pdf))
    require(len(doc.pages) == 20, "Check pagination and update equation links")
    meta = doc.metadata or {}
    require(meta.get("/Author") == "Rui Zhao", "Unexpected author metadata")
    require(meta.get("/Title") == "A mean-square estimate for Goldbach primes in arithmetic progressions",
            "Unexpected paper title")
    require("revision 5" in meta.get("/Subject", "").lower(), "Missing manuscript revision")
    first = " ".join(doc.pages[0].extract_text().split())
    require("Rui Zhao" in first and "Independent Researcher" in first, "Missing author or affiliation")
    require("CC BY 4.0" in first and any(
        ref.get_object().get("/A", {}).get("/URI") == "https://creativecommons.org/licenses/by/4.0/"
        for ref in doc.pages[0].get("/Annots", [])
    ), "Missing CC BY 4.0 notice or link")
    dests = doc.named_destinations
    pages = {key: doc.get_destination_page_number(obj) + 1 for key, obj in dests.items()}
    for key in ["theorem.1", "corollary.1"]:
        require(pages.get(key) == 1, f"{key} is missing from page 1")
    positions = {}
    for name, page in pages.items():
        match = re.fullmatch(r"equation\.\d+\.(\d+)", name)
        if match:
            n = int(match[1])
            require(n not in positions, f"Duplicate equation destination: {n}")
            positions[n] = page
    rows = (ROOT / "verification/equations.txt").read_text(encoding="utf-8").splitlines()
    index = {int(s.split("|")[0]): int(s.split("|")[1]) for s in rows}
    require(len(rows) == 24 and set(index) == set(range(1, 25)), "Unexpected equation inventory")
    require(positions == index, f"Equation destinations disagree with the index: {positions}")

    fonts, links = set(), 0
    for i, page in enumerate(doc.pages, start=1):
        fontmap = page["/Resources"]["/Font"].get_object()
        for item in fontmap.values():
            font = item.get_object()
            name = font["/BaseFont"]
            for part in font.get("/DescendantFonts", [font]):
                desc = part.get_object()["/FontDescriptor"].get_object()
                require(any(k in desc for k in ["/FontFile", "/FontFile2", "/FontFile3"]),
                        f"Missing embedded font {name} on page {i}")
            fonts.add(name)
        for ann in page["/Annots"].get_object() if "/Annots" in page else []:
            obj = ann.get_object()
            if obj.get("/Subtype") != "/Link":
                continue
            action = obj["/A"].get_object() if "/A" in obj else {}
            target = obj.get("/Dest", action.get("/D"))
            if target is not None:
                require(isinstance(target, str) and target in pages,
                        f"Unresolved link on page {i}: {target}")
                links += 1
    require(links > 0, "No internal links found")
    print(f"PASS: {len(doc.pages)} pages, {len(index)} equation destinations, "
          f"{links} internal links, {len(fonts)} embedded fonts")
    print("Theorem 1 and Corollary 1 are on page 1. Rui Zhao, revision 5, CC BY 4.0.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("pdf", type=Path, nargs="?", default=ROOT / "paper/main.pdf")
    inspect(parser.parse_args().pdf)
