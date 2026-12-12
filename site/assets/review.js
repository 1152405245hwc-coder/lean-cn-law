/* Review records are static. Free text never leaves the browser. */
(() => {
  "use strict";
  const $ = id => document.getElementById(id);
  const data = JSON.parse($("review-data").textContent);
  const en = document.documentElement.lang === "en";
  const t = (zh, english) => en ? english : zh;
  const root = $("review");
  const esc = value => String(value ?? "").replace(/[&<>"']/g, c =>
    ({"&":"&amp;", "<":"&lt;", ">":"&gt;", '"':"&quot;", "'":"&#39;"})[c]);
  const link = (href, text) => /^https:\/\/github\.com\//.test(href)
    ? '<a target="_blank" rel="noopener noreferrer" href="'+esc(href)+'">'+esc(text)+' ↗</a>' : "";
  const fmt = n => n.toLocaleString("en-US");
  const options = values => values.map(v => '<option value="'+esc(v[0])+'">'+esc(v[1])+'</option>').join("");
  const list = items => [...new Set(items)].sort((a,b) => a.localeCompare(b,"zh-CN"));
  const kinds = {
    duty:t("义务","Duty"), prohibition:t("禁止","Prohibition"), permission:t("许可","Permission"),
    right:t("权利","Right"), power:t("权力","Power"), exemption:t("豁免","Exemption"),
    staleName:t("机构旧称","Former name"), conflictingDefinition:t("定义差异","Definition"),
    danglingRef:t("引用待核","Reference"), refToInactive:t("引用旧法","Old reference"),
    punctuation:t("标点","Punctuation"), work:t("专题工作","Related work"),
    opinion:t("社区意见","Comment"), self:t("作者自查","Self-review"),
    independent:t("独立法学复核","Independent review"), adopted:t("维护者已采纳","Adopted"),
    reopened:t("重新复核","Reopened")
  };
  const heading = (title, intro, action, url) =>
    '<div class="rv-head"><div><small>LEAN-CN-LAW　 /　 '+t("法学复核","LEGAL REVIEW")+
    '</small><h1>'+title+'</h1><p>'+intro+'</p></div><a class="action-primary" href="'+url+'">'+action+' →</a></div>';
  const filters = records => '<select id="dep" aria-label="'+t("部门","Field")+'">'+options(
    [["",t("全部部门","All fields")],...list(records.map(r=>r.dep)).map(d=>[d,d])])+'</select>';
  const quote = s => '<blockquote lang="zh-CN">'+esc(s)+'</blockquote>';
  const para = (label, s) => s ? '<h3>'+label+'</h3><p lang="zh-CN">'+esc(s)+'</p>' : "";
  function sides(row) {
    return '<div class="rv-pair">'+row.sides.map(side => {
      const fields = [t("条件","Conditions"),t("例外","Exceptions"),t("期限","Time"),t("数量","Amount"),t("范围","Scope")];
      let body = side.matches.length === 1 ? side.matches[0].map((v,i) => {
        const value = Array.isArray(v) ? v.join(" / ") : v;
        return value ? '<p><b>'+fields[i]+'</b>　'+esc(value)+'</p>' : "";
      }).join("") : '<p>'+t("对应规则缺失或有多个匹配，请核原文。","Missing or ambiguous rule. Please check the source.")+'</p>';
      return '<article><h3>'+esc(side.label)+'　'+kinds[side.kind]+'</h3>'+quote(side.quote)+body+
        link(side.url,t("查看完整条文","Full provision"))+'</article>';
    }).join("")+'</div>';
  }
  function feedback(r) {
    const target=r.sides ? "discussions/1023#discussioncomment-20350745" : "issues/"+r.issue;
    return '<div class="rv-feedback">'+link(data.repo+target,t("到社区写下意见","Comment on GitHub"))+
      '<span>'+t("请注明法名、条号、依据和记录编号","Include the law, provision, reasoning and ID")+
      '　<code>'+esc(r.id.slice(0,12))+'</code></span></div>';
  }
  function detail(r) {
    const work = (r.links || []).map(l=>link(data.repo+l.source,kinds[l.kind]+" #"+l.source.split("/")[1].split("#")[0])+
      (l.reason ? '<p>'+esc(l.reviewer)+" · "+esc(l.reason)+'</p>' : "")).join("　");
    if (r.sides) return sides(r)+work+feedback(r);
    return (r.quote ? quote(r.quote) : "")+
      para(t("筛查提出的问题","Screening result"),r.example)+
      para(t("反方模型的意见","Model counterargument"),r.objection)+
      para(r.proof ? t("证明索引的说明","Proof index note") : t("仍需核对","Open question"),r.summary)+
      '<div class="rv-links">'+link(r.url,r.number ? t("查看分册","Report") : t("条文镜像","Source mirror"))+
      (r.proof ? link(data.repo+"blob/main/"+r.proof+(r.line?"#L"+r.line:""),t("查看证明","Proof")) : "")+
      (r.related||[]).map(id=>'<a href="#'+esc(id)+'">'+t("关联线索","Related")+' '+esc(id)+'</a>').join("")+
      work+'</div>'+feedback(r);
  }
  const notes = [
    t("每条线索都附有具体疑问。先核对原文，再看算例用了哪些前提。","Read the source first, then check the assumptions. Source excerpts and research notes remain in Chinese."),
    t("两段话用词相似，也可能是在规定义务和相应责任。请核对主体、适用条件和例外。","Shared wording can signal complementary duties and sanctions. Compare parties, conditions and exceptions."),
    t("算例展示特定条件下的计算结果。是否符合实际适用条件，仍需核对。","These calculations depend on assumptions. Check when the provisions apply."),
    t("含全国性法律和国务院行政法规。旧称、引用或定义差异都需要结合版本核对。","Laws and administrative regulations. Check names, references and definitions against the relevant edition.")
  ];
  const proof = r=>!!r.proof;
  const opinion = r=>r.links?.some(x=>["opinion","self"].includes(x.kind));
  const reviewed = r=>["independent","adopted"].includes(r.status);
  const progress = [
    [t("全部记录","All records"),()=>true],
    [t("高优先级","High priority"),r=>r.high],
    [t("有证明链接","Proof linked"),proof],
    [t("有专题工作","Related work"),r=>r.links?.some(x=>x.kind==="work")],
    [t("有意见或自查","Comment or self-review"),opinion],
    [t("已登记独立复核","Independent review recorded"),reviewed],
    [t("维护者已采纳","Adopted"),r=>r.status==="adopted"],
    [t("尚无证明链接","No proof link"),r=>!proof(r)],
    [t("数值筛查额外发现","Additional solver records"),r=>r.overlap===false]
  ];
  function index() {
    const names=[t("语义线索","Questions"),t("条款配对","Pairs"),t("数值反例","Calculations"),t("文本检查","Text checks")];
    const records=data.groups.flat();
    const searchable = new Map(records.map(r=>[r.id,JSON.stringify(r).toLowerCase()]));
    const ids=new Set(data.pilot);
    root.innerHTML=heading(t("法条复核索引","Review index"),
      t("从你熟悉的法律开始。选一条线索，看看原文是否支持程序得出的结论。","Choose a law you know. Does its wording support the result?"),
      t("试着复核一组","Try a pair"),"pilot.html")+
      '<nav class="rv-tabs">'+names.map((name,i)=>'<button>'+name+' <span>'+fmt(data.groups[i].length)+'</span></button>').join("")+
      '</nav><div class="rv-bar"><input id="q" type="search" aria-label="'+t("搜索","Search")+
      '" placeholder="'+t("搜索法名、条号、关键词或编号","Law, article, keywords or ID")+'">'+filters(records)+
      '<select id="state" aria-label="'+t("证据","Evidence")+'"></select><button id="clear">'+t("重置","Reset")+
      '</button></div><p id="note"></p><div id="summary" aria-live="polite"></div><div id="list"></div>'+
      '<div class="rv-pages"><button id="prev">'+t("上一页","Previous")+'</button><span id="page"></span>'+
      '<button id="next">'+t("下一页","Next")+'</button></div><p class="rv-foot">'+
      link(data.repo+"blob/main/docs/"+(en?"en/":"")+"review/examples.md",t("三个例子读懂证明","Three worked examples"))+"　"+
      t("各清单可能指向同一问题，数量不能相加。复核进度只计已登记的公开记录。条款引文和问题说明来自项目的自动筛查，空白处仍需查证。语料基准日 ", "Lists may overlap. Only linked reviews count here. Excerpts and research notes come from automated screening. Corpus date ")+
      esc(data.date)+' · '+link(data.repo+"discussions/1023#discussioncomment-20350745",t("参与讨论","Discussion"))+'</p>';
    const tabs = root.querySelectorAll(".rv-tabs button");
    let group=0, page=0;
    function draw(n=0) {
      const terms=$("q").value.toLowerCase().trim().split(/\s+/);
      const predicate=progress[Number($("state").value)][1];
      const found=data.groups[group].filter(r=>
        (!$("dep").value || r.dep===$("dep").value) && predicate(r) &&
        (!terms[0] || terms.every(word=>searchable.get(r.id).includes(word))));
      page=n;
      $("summary").textContent=t("找到 ","Showing ")+fmt(found.length)+t(" 条"," records")+
        (group===0 ? "　·　"+found.filter(proof).length+t(" 条有证明链接"," with proof links")+"　·　"+
        found.filter(reviewed).length+t(" 条已登记独立复核"," independent reviews recorded") : "");
      $("page").textContent=(page+1)+" / "+Math.max(1,Math.ceil(found.length/15));
      $("prev").disabled=page===0;
      $("next").disabled=(page+1)*15>=found.length;
      $("list").innerHTML=found.slice(page*15,page*15+15).map(r=>{
        const tags=[r.status && kinds[r.status],r.high && t("高优先级","Priority"), proof(r) && t("有证明","Proof"),
          opinion(r) && t("有意见","Feedback"), r.kind && kinds[r.kind],
          ids.has(r.id) && t("试点","Sample")].filter(Boolean).join(" · ");
        const title=r.sides ? r.sides.map(s=>s.label).join(" / ")+" · "+r.actor : r.headline;
        return '<details class="rv-entry" id="r-'+esc(r.id)+'"><summary><small>'+esc(r.dep)+
          (r.number ? '<br> № '+r.number : "")+'</small><span><strong>'+esc(r.title)+'</strong> <small>'+
          esc(r.date)+'</small><span class="rv-desc">'+esc(title)+'</span></span><small>'+tags+
          '</small></summary><div class="rv-content">'+detail(r)+'</div></details>';
      }).join("") || '<p>'+t("没有匹配项。试试其他关键词，或重置筛选。","No matches. Change the search or reset filters.")+'</p>';
    }
    function select(i) {
      group=i;
      tabs.forEach((tab,k)=>tab.setAttribute("aria-pressed",k===i));
      $("q").value=$("dep").value="";
      $("state").innerHTML=options([[0,1,2,3,4,5,6,7],[0,5,6],[0,2,5,6,8],[0,5,6]][i].map(k=>[k,progress[k][0]]));
      $("note").textContent=notes[i];
      draw();
    }
    function route(){
      const id=location.hash.slice(1);
      const i=data.groups.findIndex(g=>g.some(r=>r.id===id));
      select(Math.max(i,0));
      if(i>=0){$("q").value=id;draw();const el=$("r-"+id);el.open=true;el.scrollIntoView();}
    }
    tabs.forEach((b,i)=>b.onclick=()=>{if(location.hash) history.replaceState(null,"",location.href.split("#")[0]);select(i);});
    for(const id of ["q","dep","state"]) $(id).oninput=()=>draw();
    $("clear").onclick=()=>select(group);
    for(const [id,k] of [["next",1],["prev",-1]]) $(id).onclick=()=>{draw(page+k);$("summary").scrollIntoView();};
    window.addEventListener("hashchange",route);
    route();
  }
  function pilot() {
    const choices=[
      ["",t("请选择","Choose one")],["duty",t("义务与相应责任","Duty and consequence")],
      ["exception",t("一般规定与例外","General rule and exception")],
      ["separate",t("适用条件不相交","Different conditions")],["compatible",t("可以同时遵守","Compatible")],
      ["priority",t("有明确的优先规定","Resolved by priority")],["conflict",t("同一情形下疑似冲突","Potential conflict")],
      ["model",t("抽取或理解有误","Reading or extraction error")],["unknown",t("材料不足，需要进一步核对","More evidence needed")]
    ];
    const all=data.pilot;
    let batch=all, i=0, dirty=false;
    const drafts=new Map();
    const version="review-1/"+data.edition+"/"+all.map(r=>r.sampleKey.slice(0,12)).join(".");
    root.innerHTML=heading(t("这两条规定能同时遵守吗？","Can both rules be followed?"),
      t("请先核对两段话是否针对同一主体、同一行为和同一时间，再看有没有例外。","Check the parties, conduct and timing first. Then look for exceptions."),
      t("返回索引","Review index"),"review.html")+
      '<div class="rv-bar rv-travel">'+filters(all)+'<button id="prev">'+t("上一组","Previous")+'</button><span id="pos"></span>'+
      '<button id="next">'+t("下一组","Next")+'</button><span id="done" aria-live="polite"></span></div>'+
      '<div id="case"></div><div class="rv-form"><h2>'+t("你的判断","Your assessment")+'</h2>'+
      '<p>'+t("有一条明确的依据就值得记录。缺少材料时，可以写下还需要查什么。","Cite the provision that changes the result, or explain what is missing.")+'</p>'+
      '<div class="rv-bar"><select id="decision" aria-label="'+t("判断","Assessment")+'">'+options(choices)+'</select>'+
      '<input id="who" maxlength="90" placeholder="'+t("署名或代号（可选）","Name or alias (optional)")+'" aria-label="'+t("署名","Name")+'"></div>'+
      '<textarea id="why" rows="4" maxlength="10000" aria-label="'+t("依据","Reasons")+'" placeholder="'+
      t("请注明法源和版本。如果认为有冲突，举一个具体例子，说明为什么两条规定无法同时遵守。","Give sources and dates. If you see a conflict, describe a situation in which both rules cannot be followed.")+'"></textarea>'+
      '<div class="rv-bar"><button class="action-primary" id="save">'+t("导出复核记录","Export notes")+'</button>'+
      '<button id="load">'+t("继续上次的记录","Import notes")+'</button><input id="file" type="file" accept=".json" hidden>'+
      '<span id="message" role="status"></span></div><p class="rv-foot">'+
      t("填写内容只在当前页面保留。关闭前请导出文件，下次可导入继续。公开留言前，请删去个人信息。","Notes stay on this page. Export before closing and import next time. Remove private information before posting.")+
      '</p></div><details class="rv-foot"><summary>'+t("这 80 组是怎么选的？","How were the 80 pairs selected?")+'</summary><p>'+
      t("每个部门选 10 组。按原表的文字重合分，恰好 4 分和至少 5 分的各取 5 组。抽样顺序固定。此样本用于试行复核流程，不能直接推算全国缺陷比例。","Five pairs per field with overlap score 4 and five with score ≥5, in a repeatable order. This pilot cannot estimate national defect rates.")+'</p></details>';
    function progress(){
      const n=[...drafts.values()].filter(x=>x.choice && x.reason.trim()).length;
      $("done").textContent=t("已填判断及依据 ","With assessment and reasons ")+n+" / "+all.length;
    }
    function show(){
      const r=batch[i], draft=drafts.get(r.id);
      $("pos").textContent=(i+1)+" / "+batch.length;
      $("prev").disabled=!i; $("next").disabled=i+1===batch.length;
      $("case").innerHTML='<h2>'+esc(r.title)+'</h2><small>'+esc(r.dep)+'　·　'+esc(r.actor)+'　·　'+
        t("施行日期 ","Effective ")+esc(r.date)+'</small>'+sides(r)+
        '<p class="rv-foot">'+t("以上是抽取的片段。未列出例外时，仍需查阅完整条文。","Excerpts only. Check the full text for further exceptions.")+'</p>'+feedback(r);
      $("decision").value=draft?.choice || "";
      $("why").value=draft?.reason || "";
      progress();
    }
    function edit(){
      const id=batch[i].id, choice=$("decision").value, reason=$("why").value;
      if(choice || reason) drafts.set(id,{id,choice,reason});
      else drafts.delete(id);
      dirty=true; $("message").textContent=t("尚未导出","Unsaved"); progress();
    }
    $("decision").oninput=$("why").oninput=$("who").oninput=edit;
    $("dep").onchange=()=>{batch=all.filter(r=>!$("dep").value||r.dep===$("dep").value);i=0;show();};
    $("next").onclick=()=>{i++;show();}; $("prev").onclick=()=>{i--;show();};
    $("save").onclick=()=>{
      const payload={version,author:$("who").value,records:[...drafts.values()].map(x=>{
        const row=all.find(r=>r.id===x.id);
        return {...x,law:row.title,articles:row.sides.map(s=>s.label),sources:row.sides.map(s=>s.url)};
      })};
      const a=document.createElement("a");
      a.href=URL.createObjectURL(new Blob([JSON.stringify(payload,null,2)],{type:"application/json"}));
      a.download="legal-review-"+data.date+".json";a.click();
      setTimeout(()=>URL.revokeObjectURL(a.href),5000);
      dirty=false; $("message").textContent=t("请检查下载文件","Check your download");
    };
    $("load").onclick=()=>$("file").click();
    $("file").onchange=async()=>{
      const file=$("file").files[0];if(!file)return;
      try {
        if(file.size>5000000)throw Error();
        const p=JSON.parse(await file.text());
        if(p.version!==version || !Array.isArray(p.records) || typeof p.author!=="string" || p.author.length>90)throw Error();
        const next=new Map();
        for(const x of p.records){
          if(!all.some(r=>r.id===x.id) || next.has(x.id) || !choices.some(c=>c[0]===x.choice) ||
            typeof x.reason!=="string" || x.reason.length>10000)throw Error();
          next.set(x.id,{id:x.id,choice:x.choice,reason:x.reason});
        }
        if(dirty && !confirm(t("用导入的记录替换尚未导出的内容？","Replace unsaved notes?")))return;
        drafts.clear(); next.forEach((x,k)=>drafts.set(k,x));
        $("who").value=p.author; dirty=false; show();
        $("message").textContent=t("已导入 ","Imported ")+drafts.size;
      } catch {
        $("message").textContent=t("文件格式或样本版本不符，保留当前记录。","File or sample mismatch. Current notes kept.");
      } finally {$("file").value="";}
    };
    window.addEventListener("beforeunload",e=>{if(dirty){e.preventDefault();e.returnValue="";}});
    show();
  }
  if(data.groups) index(); else pilot();
})();
