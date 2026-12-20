const {chromium}=require("playwright");
// Optional offline checks. Run from the project root with Playwright available.
// The first argument may point to a standalone reader. The second is an optional
// existing folder for screenshots. The default browser is Playwright Chromium.
const path=require("node:path");
const {pathToFileURL}=require("node:url");
const assert=require("node:assert/strict");
(async()=>{
 const browser=await chromium.launch({channel:process.env.PLAYWRIGHT_CHANNEL||undefined,headless:true,args:["--disable-background-networking","--disable-component-update","--no-first-run"]});
 try {
  const url=pathToFileURL(path.resolve(process.argv[2]||path.join(__dirname,"../docs/index.html"))).href,dir=process.argv[3]&&path.resolve(process.argv[3]);
  for(const width of [1440,390]){
   const page=await browser.newPage({viewport:{width,height:width===390?844:990},offline:true});
   const errors=[],network=[];
   page.on("request",r=>{if(!r.url().startsWith("file:"))network.push(r.url())});
   page.on("pageerror",e=>errors.push(e.message));
   page.setDefaultTimeout(9000);
   const L=s=>page.locator("#"+s);
   const ready=async(hash)=>{
    const [v,k]=hash.slice(1).split("/");
    await page.waitForFunction(([v,k,hash])=>location.hash===hash&&document.getElementById("edition").value===v&&document.getElementById("name").textContent===decodeURIComponent(k),[v,k,hash]);
   };
   const go=async hash=>{await page.evaluate(h=>location.hash=h,hash);await ready(hash)};
   await page.goto(url);
   assert.equal(await L('name').innerText(),'single_main');
   const db=await page.evaluate(()=>JSON.parse(document.getElementById('data').textContent).eqs);
   assert.equal(db.length,24);
   assert.equal(await page.locator('meta[name="author"]').getAttribute("content"), "Rui Zhao");
   await L("credit").click();
   assert(await L("licence").isVisible());
   assert((await L("licence").innerText()).includes("END OF TERMS AND CONDITIONS"));
   assert(await page.evaluate(()=>document.documentElement.scrollWidth<=innerWidth+1));
   await L("credit").click();
   await page.evaluate(()=>window.scrollTo(0,0));
   for(const zh of [false,true]){
    if(zh)await L('lang').click();
    assert((await L("credit").innerText()).includes(zh?"赵瑞":"Rui Zhao"));
    await go("#full/single_main/1");
    await page.evaluate(async()=>{
      scrollTo(0,0);
      await document.fonts.ready;
      await new Promise(done=>requestAnimationFrame(()=>requestAnimationFrame(done)));
    });
    if(width<730)assert(await L('links').evaluate(node=>node.scrollWidth<=node.clientWidth+1));
    if(dir)await page.screenshot({path:path.join(dir,'review-'+width+(zh?'-zh':'-en')+'.png')});
    for(const v of ['full','reading']){
     await go('#'+v+'/ImprovedGoal');
     for(let i=0;i<24;i++){
      const k=db[i][v][0],expected='#'+v+'/'+encodeURIComponent(k)+'/'+(i+1);
      assert.equal(await L('equations a').nth(i).getAttribute('href'),expected);
      if(width<730)await L('mobile').selectOption(String(i));else await L('equations a').nth(i).click();
      await ready(expected);
      const res=await page.evaluate(()=>{
        const $=id=>document.getElementById(id);
        return [document.querySelectorAll('#equations a.on').length,$('mobile').value,$('topic').textContent,$('about').textContent,$('code').textContent.includes($('name').textContent),document.documentElement.scrollWidth<=innerWidth+1]
      });
      assert.equal(res[0],1);assert.equal(res[1],String(i));
      assert(res[2].includes('('+(i+1)+')')&&res[2].includes(db[i].title[+zh]),res[2]);
      assert.equal(res[3],db[i].note[+zh]);assert(res[4]&&res[5],expected+' clip or code mismatch');
     }
     await go('#'+v+'/BoxOutcome.remainder/17');
     await L('related a').filter({hasText:'improvedSplit'}).click();
     await ready('#'+v+'/improvedSplit/17');
     assert((await L('topic').innerText()).includes('(17)'));
     assert.equal(await L('equations .on').count(),1);
     assert.equal(await L('contexts a').count(),2);
     await L('contexts a').filter({hasText:'(19)'}).click();
     await ready('#'+v+'/improvedSplit/19');
     await page.waitForFunction(()=>document.getElementById("topic").textContent.includes('(19)'));
     await page.goBack();await ready('#'+v+'/improvedSplit/17');
     await go('#'+v+'/improvedSplit');
     assert.equal(await L('contexts a').count(),2);
     assert.equal(await L('equations .on').count(),0);
     await L('find').fill(zh?'公式 17':'eq 17');
     assert.equal(await L('hits a').count(),db[16][v].length);
     await L('find').press('Enter');await ready('#'+v+'/BoxOutcome.remainder/17');
     await L('find').fill('GoldbachReview.fejer_window');await L('find').press('Enter');
     await ready('#'+v+'/fejer_window');
     await L('find').fill('');await L('wrap').click();await L('wrap').click();
     console.log('PASS',width,zh?'ZH':'EN',v,'all 24 equations, search, shared declaration and history');
    }
   }
   await go('#reading/Raw.fourth/11');await L('edition').selectOption('full');await ready('#full/Raw.fourth/11');
   await go('#full/single_main/1');await L('edition').selectOption('reading');await ready('#reading/improved_distribution/1');
   await L('links a').nth(1).click();await ready('#full/single_exceptional');
   await L('module').selectOption('Target');assert((await L('hits a').count())>1);
   await L('hits a').first().click();await page.waitForFunction(()=>document.getElementById('path').textContent.includes('Target.lean'));
   await L('module').selectOption('');await L('find').fill('randomnotpresent');assert.equal(await L('hits a').count(),0);
   await L('find').fill('');await go('#full/single_main');
   const d=await L('deps a').first().getAttribute('href');await L('deps a').first().click();await ready(d);
   await page.evaluate(()=>location.hash='full/%zz');await page.waitForFunction(()=>document.getElementById('name').textContent==='single_main');
   assert.deepEqual(errors,[]);assert.deepEqual(network,[]);
   console.log('PASS',width,'editions, filters, dependencies, malformed fragment and offline check');
   await page.close()
  }
 } finally {await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
