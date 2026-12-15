/* Shared by the ledger and the question index. Keep the pilot blind. */
window.practiceDetails = function (row, hideVerdict) {
  const en = document.documentElement.lang === "en";
  const t = (zh, english) => en ? english : zh;
  if (!row) return '<p class="practice-note">' + t("实务判定 · 暂无记录", "Practice · No record") + '</p>';
  const details = document.createElement("details");
  details.className = "practice-detail";
  function add(tag, text) {
    const node = document.createElement(tag);
    node.textContent = text;
    details.appendChild(node);
    return node;
  }
  const label = en ? row.english : row.status;
  add("summary", hideVerdict ? t("查看实务材料与初判", "See practice evidence and assessment")
    : t("实务判定 · ", "Practice · ") + label + (en ? "" : "　" + row.scope));
  add("small", row.as_of + t(" · AI 辅助整理，待独立法学复核", " · AI-assisted, pending independent legal review"));
  add("h4", label + " · " + row.scope);
  if (row.slug === "failed") add("p", t("仅记录公开材料所载阶段的结果，不推断主观规避意图。",
    "Limited to the reported stage. No inference of intent."));
  if (row.slug === "closed") add("p", t("仅指所查分支已有处理路径，其他情形仍须核查。",
    "Only the tested branch is addressed. Other scenarios require review."));
  for (const [title, value] of [
    [t("检验问题", "Question"), row.claim_tested],
    [t("判定依据", "Evidence") + " · " + row.evidence_group, row.reason],
    [t("证据边界", "Limitations"), row.limits]
  ]) {
    add("strong", title);
    add("p", value).lang = "zh-CN";
  }
  function link(url, label) {
    const target = new URL(url);
    if (target.protocol !== "https:") return;
    const a = add("a", label + " ↗");
    a.href = target.href;
    a.target = "_blank";
    a.rel = "noopener noreferrer";
  }
  link(row.record, t("原始检索记录", "Research record"));
  row.public_sources.forEach((url, i) => link(url, (i + 1) + " · " + new URL(url).hostname));
  return details.outerHTML;
};
