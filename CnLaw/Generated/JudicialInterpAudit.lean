/-!
# CnLaw.Generated.JudicialInterpAudit — 两高司法解释全量静态体检内核证明

镜像锚点：`lexifina/china-law@8cfb75cfc5f3fb8a27e225d57c8d5203f5c9c90f` · 基准日：`2026-12-12`
覆盖固定镜像全部 727 个两高司法解释目录（最高人民法院 681 个、最高人民检察院 46 个；现行有效扫描 576 件，逐条解析 9016 条）。
请勿手工修改；重生成运行 `python scripts/ji_static_audit.py --mirror <path> --write`。
-/

namespace CnLaw.Generated.JudicialInterpAudit

def asOfDay : Nat := 20261212
def pinnedMirrorCommit : String := "8cfb75cfc5f3fb8a27e225d57c8d5203f5c9c90f"
def mirrorDirectoryCount : Nat := 727
def spcDirectoryCount : Nat := 681
def sppDirectoryCount : Nat := 46
def liveScannedCount : Nat := 576
def amendedOrSupersededCount : Nat := 7
def repealedCount : Nat := 137
def undeterminedCount : Nat := 7
def totalArticlesScanned : Nat := 9016

structure RepealedStatuteEntry where
  shortTitle : String
  repealedOn : Nat
  deriving DecidableEq, Repr

structure RepealedCitationWitness where
  faultId : String
  sourceJI : String
  targetStatute : String
  deriving DecidableEq, Repr

structure DanglingArticleWitness where
  faultId : String
  sourceJI : String
  targetStatute : String
  citedBase : Nat
  targetMaxBase : Nat
  deriving DecidableEq, Repr

structure DanglingParaWitness where
  faultId : String
  sourceJI : String
  targetStatute : String
  targetArt : String
  citedPara : Nat
  actualParas : Nat
  deriving DecidableEq, Repr

structure NumberingGapWitness where
  faultId : String
  jiTitle : String
  prevBase : Nat
  nextBase : Nat
  deriving DecidableEq, Repr

structure PunctuationWitness where
  faultId : String
  jiTitle : String
  leftCount : Nat
  rightCount : Nat
  deriving DecidableEq, Repr

private theorem list_all_append {α : Type} {p : α → Bool} {xs ys : List α}
    (hx : xs.all p = true) (hy : ys.all p = true) :
    (xs ++ ys).all p = true := by
  simp [List.all_append, hx, hy]

def repealedRegistry : List RepealedStatuteEntry := [
  ⟨"中外合作经营企业法", 20200101⟩,
  ⟨"中外合资经营企业法", 20200101⟩,
  ⟨"侵权责任法", 20210101⟩,
  ⟨"公路管理条例", 20110701⟩,
  ⟨"农业税条例", 20060101⟩,
  ⟨"劳动教养试行办法", 20131228⟩,
  ⟨"合同法", 20210101⟩,
  ⟨"噪声污染防治法", 20260815⟩,
  ⟨"固体废物污染环境防治法", 20260815⟩,
  ⟨"国家预算管理条例", 19950101⟩,
  ⟨"土壤污染防治法", 20260815⟩,
  ⟨"城市房屋拆迁管理条例", 20110121⟩,
  ⟨"外资企业法", 20200101⟩,
  ⟨"外资金融机构管理条例", 20061211⟩,
  ⟨"大气污染防治法", 20260815⟩,
  ⟨"女职工劳动保护规定", 20120428⟩,
  ⟨"婚姻法", 20210101⟩,
  ⟨"导游人员管理暂行规定", 19991001⟩,
  ⟨"技术合同法", 19991001⟩,
  ⟨"担保法", 20210101⟩,
  ⟨"排污费征收使用管理条例", 20180101⟩,
  ⟨"收养法", 20210101⟩,
  ⟨"放射性污染防治法", 20260815⟩,
  ⟨"期货交易管理暂行条例", 20070415⟩,
  ⟨"民法总则", 20210101⟩,
  ⟨"民法通则", 20210101⟩,
  ⟨"水污染防治法", 20260815⟩,
  ⟨"水路运输管理条例", 20130101⟩,
  ⟨"治安管理处罚条例", 20060301⟩,
  ⟨"测绘成果管理规定", 20060901⟩,
  ⟨"海关法行政处罚实施细则", 20041101⟩,
  ⟨"海洋环境保护法", 20260815⟩,
  ⟨"涉外经济合同法", 19991001⟩,
  ⟨"清洁生产促进法", 20260815⟩,
  ⟨"物权法", 20210101⟩,
  ⟨"环境保护法", 20260815⟩,
  ⟨"环境影响评价法", 20260815⟩,
  ⟨"社会力量办学条例", 20030901⟩,
  ⟨"经济合同法", 19991001⟩,
  ⟨"继承法", 20210101⟩,
  ⟨"耕地占用税暂行条例", 20190901⟩,
  ⟨"船舶吨税暂行条例", 20180701⟩,
  ⟨"营业税暂行条例", 20171119⟩,
  ⟨"行政监察法", 20180320⟩,
  ⟨"车船税暂行条例", 20120101⟩,
  ⟨"车辆购置税暂行条例", 20190701⟩,
  ⟨"道路交通管理条例", 20040501⟩,
  ⟨"铁路运输安全保护条例", 20140101⟩
]

def isRepealedBefore (name : String) (day : Nat) : Bool :=
  repealedRegistry.any (fun r => r.shortTitle == name && r.repealedOn ≤ day)

/-- Court accounting conservation: SPC (681) + SPP (46) equals 727 mirrored JI directories. -/
theorem court_partition_sound :
    spcDirectoryCount + sppDirectoryCount = mirrorDirectoryCount := by decide

/-- Mirror accounting conservation: four-state reconciled partition sums to 727 JI directories. -/
theorem catalog_partition_sound :
    liveScannedCount + amendedOrSupersededCount + repealedCount + undeterminedCount = mirrorDirectoryCount := by decide

/-- Every recorded repealed statute/regulation in the registry took effect on or before `asOfDay`. -/
theorem repealed_registry_dates_valid :
    repealedRegistry.all (fun r => r.repealedOn ≤ asOfDay) = true := by decide

def repealedCitationWitnesses : List RepealedCitationWitness := [
  ⟨"8803375cc242", "最高人民法院关于审理企业破产案件若干问题的规定", "担保法"⟩,
  ⟨"e2e140bbcb09", "最高人民法院关于审理企业破产案件若干问题的规定", "民法通则"⟩,
  ⟨"98fd1ebaf6b4", "最高人民法院关于审理房屋登记案件若干问题的规定", "物权法"⟩,
  ⟨"9ccea1041f9f", "最高人民法院关于审理涉及会计师事务所在审计业务活动中民事侵权赔偿案件的若干规定", "民法通则"⟩,
  ⟨"0b7aa28e3f27", "最高人民法院关于审理涉及农村集体土地行政案件若干问题的规定", "物权法"⟩,
  ⟨"e74ae81650f9", "最高人民法院关于审理涉及农村集体土地行政案件若干问题的规定", "物权法"⟩,
  ⟨"bac4c01a3ded", "最高人民法院关于审理环境侵权责任纠纷案件适用法律若干问题的解释", "环境保护法"⟩,
  ⟨"74b6f4018558", "最高人民法院关于审理环境侵权责任纠纷案件适用法律若干问题的解释", "水污染防治法"⟩,
  ⟨"b76773a1b92b", "最高人民法院关于审理环境侵权责任纠纷案件适用法律若干问题的解释", "大气污染防治法"⟩,
  ⟨"d0a030b320e3", "最高人民法院关于审理环境侵权责任纠纷案件适用法律若干问题的解释", "海洋环境保护法"⟩,
  ⟨"72a94c0d9dad", "最高人民法院关于审理环境侵权责任纠纷案件适用法律若干问题的解释", "环境保护法"⟩,
  ⟨"72d348423827", "最高人民法院关于审理环境侵权责任纠纷案件适用法律若干问题的解释", "环境保护法"⟩,
  ⟨"4cb73f63aadd", "最高人民法院关于审理矿业权纠纷案件适用法律若干问题的解释", "环境保护法"⟩,
  ⟨"bd30e4943c3f", "最高人民法院关于审理船舶碰撞纠纷案件若干问题的规定", "民法通则"⟩,
  ⟨"961589b5f32a", "最高人民法院关于当事人申请财产保全错误造成案外人损失应否承担赔偿责任问题的解释", "民法通则"⟩,
  ⟨"86d2bb490855", "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "环境保护法"⟩,
  ⟨"bf87556a9156", "最高人民法院行政审判庭关于出售淫秽物品如何计算追溯期限问题的电话答复", "治安管理处罚条例"⟩
]

/-- Every proved repealed-statute citation targets a norm repealed on or before `asOfDay`. -/
theorem all_repealed_citations_verified :
    repealedCitationWitnesses.all (fun w => isRepealedBefore w.targetStatute asOfDay) = true := by decide

def danglingOutOfRangeWitnesses : List DanglingArticleWitness := [
]

/-- Every proved out-of-range dangling citation exceeds the target statute/JI maximum article. -/
theorem all_dangling_out_of_range_verified :
    danglingOutOfRangeWitnesses.all (fun w => w.targetMaxBase < w.citedBase) = true := by decide

def danglingParaWitnesses_chunk_0 : List DanglingParaWitness := [
  ⟨"c14f3b4b5bf6", "人民检察院民事诉讼监督规则", "民事诉讼法", "44", 2, 1⟩,
  ⟨"f5719e8418ca", "人民检察院民事诉讼监督规则", "民事诉讼法", "208", 3, 1⟩,
  ⟨"1242158c0322", "人民检察院民事诉讼监督规则", "民事诉讼法", "208", 3, 1⟩,
  ⟨"71c7bade4e68", "最高人民检察院关于审查起诉期间犯罪嫌疑人脱逃或者患有严重疾病的应当如何处理的批复", "刑事诉讼法", "171", 2, 1⟩,
  ⟨"1bbec8224440", "最高人民检察院关于审查起诉期间犯罪嫌疑人脱逃或者患有严重疾病的应当如何处理的批复", "刑事诉讼法", "171", 2, 1⟩,
  ⟨"7d834725c70b", "最高人民检察院关于构成嫖宿幼女罪主观上是否需要具备明知要件的解释", "刑法", "360", 2, 1⟩,
  ⟨"e90daba8c49c", "最高人民法院关于人民法院办理仲裁裁决执行案件若干问题的规定", "民事诉讼法", "237", 2, 1⟩,
  ⟨"d4aba7c60491", "最高人民法院关于人民法院办理仲裁裁决执行案件若干问题的规定", "民事诉讼法", "237", 2, 1⟩,
  ⟨"4b9d1f24569b", "最高人民法院关于人民法院办理仲裁裁决执行案件若干问题的规定", "民事诉讼法", "237", 2, 1⟩,
  ⟨"8b8bf8c7d42e", "最高人民法院关于人民法院办理仲裁裁决执行案件若干问题的规定", "民事诉讼法", "237", 2, 1⟩,
  ⟨"835d64b4024f", "最高人民法院关于人民法院办理仲裁裁决执行案件若干问题的规定", "民事诉讼法", "237", 2, 1⟩,
  ⟨"3bb9515d6bdc", "最高人民法院关于人民法院办理仲裁裁决执行案件若干问题的规定", "民事诉讼法", "237", 2, 1⟩,
  ⟨"caaadc082f4d", "最高人民法院关于仲裁机构“先予仲裁”裁决或者调解书立案、执行等法律适用问题的批复", "民事诉讼法", "237", 2, 1⟩,
  ⟨"39effd5caed3", "最高人民法院关于公证债权文书执行若干问题的规定", "民事诉讼法", "238", 2, 1⟩,
  ⟨"fcb15daa642c", "最高人民法院关于审理仲裁司法审查案件若干问题的规定", "民事诉讼法", "237", 2, 1⟩,
  ⟨"87a083fa1a9d", "最高人民法院关于审理侵害知识产权民事案件适用惩罚性赔偿的解释", "反不正当竞争法", "17", 3, 1⟩,
  ⟨"1338a8501019", "最高人民法院关于审理侵犯专利权纠纷案件应用法律若干问题的解释", "专利法", "59", 2, 1⟩,
  ⟨"42d12b829680", "最高人民法院关于审理侵犯商业秘密民事案件适用法律若干问题的规定", "反不正当竞争法", "9", 4, 2⟩,
  ⟨"d3f80f9adab3", "最高人民法院关于审理侵犯商业秘密民事案件适用法律若干问题的规定", "反不正当竞争法", "9", 4, 2⟩,
  ⟨"23e4838184bc", "最高人民法院关于审理侵犯商业秘密民事案件适用法律若干问题的规定", "反不正当竞争法", "9", 4, 2⟩,
  ⟨"7672bc37c28f", "最高人民法院关于审理侵犯商业秘密民事案件适用法律若干问题的规定", "反不正当竞争法", "9", 4, 2⟩,
  ⟨"b899f770fe1d", "最高人民法院关于审理侵犯商业秘密民事案件适用法律若干问题的规定", "反不正当竞争法", "9", 4, 2⟩,
  ⟨"ef5f48f98bef", "最高人民法院关于审理侵犯商业秘密民事案件适用法律若干问题的规定", "反不正当竞争法", "9", 3, 2⟩,
  ⟨"9b761abe177d", "最高人民法院关于审理侵犯商业秘密民事案件适用法律若干问题的规定", "反不正当竞争法", "32", 2, 1⟩,
  ⟨"ac98cce39f7b", "最高人民法院关于审理侵犯商业秘密民事案件适用法律若干问题的规定", "反不正当竞争法", "17", 4, 1⟩,
  ⟨"ea02508e75c0", "最高人民法院关于审理国际贸易行政案件若干问题的规定", "行政诉讼法", "71", 2, 1⟩,
  ⟨"9188b54a1799", "最高人民法院关于审理拐卖妇女案件适用法律有关问题的解释", "刑事诉讼法", "128", 2, 1⟩,
  ⟨"9791831c35f2", "最高人民法院关于审理涉及农村集体土地行政案件若干问题的规定", "行政处罚法", "29", 2, 1⟩,
  ⟨"3734870b2518", "最高人民法院关于审理船舶碰撞纠纷案件若干问题的规定", "海商法", "169", 3, 1⟩,
  ⟨"b55bddfee054", "最高人民法院关于审理船舶碰撞纠纷案件若干问题的规定", "海商法", "169", 2, 1⟩,
  ⟨"1fe7ac419f35", "最高人民法院关于民事诉讼证据的若干规定", "民事诉讼法", "65", 2, 1⟩,
  ⟨"17b70d3328d6", "最高人民法院关于知识产权民事诉讼证据的若干规定", "民事诉讼法", "65", 2, 1⟩
]

def danglingParaWitnesses_chunk_1 : List DanglingParaWitness := [
  ⟨"697454cf1400", "最高人民法院关于适用《中华人民共和国仲裁法》若干问题的解释", "仲裁法", "20", 2, 1⟩,
  ⟨"6e66e1a6085c", "最高人民法院关于适用《中华人民共和国仲裁法》若干问题的解释", "仲裁法", "20", 2, 1⟩,
  ⟨"435d7400c5ce", "最高人民法院关于适用《中华人民共和国公司法》若干问题的规定（二）", "公司法", "151", 3, 2⟩,
  ⟨"9bb9ce08d7dc", "最高人民法院关于适用《中华人民共和国公司法》若干问题的规定（二）", "公司法", "151", 3, 2⟩,
  ⟨"3084b4b96a36", "最高人民法院关于适用《中华人民共和国公司法》若干问题的规定（四）", "公司法", "37", 2, 1⟩,
  ⟨"a294fe3e1211", "最高人民法院关于适用《中华人民共和国公司法》若干问题的规定（四）", "公司法", "71", 3, 2⟩,
  ⟨"cc145f503dd8", "最高人民法院关于适用《中华人民共和国公司法》若干问题的规定（四）", "公司法", "71", 3, 2⟩,
  ⟨"bb998dcd2637", "最高人民法院关于适用《中华人民共和国公司法》若干问题的规定（四）", "公司法", "151", 3, 2⟩,
  ⟨"fc562d72b0e3", "最高人民法院关于适用《中华人民共和国刑事诉讼法》的解释", "民事诉讼法", "101", 3, 2⟩,
  ⟨"d550ba47546c", "最高人民法院关于适用《中华人民共和国反不正当竞争法》若干问题的解释", "反不正当竞争法", "12", 2, 1⟩,
  ⟨"653a8bda0611", "最高人民法院关于适用《中华人民共和国反不正当竞争法》若干问题的解释", "反不正当竞争法", "12", 2, 1⟩,
  ⟨"1228d2ef54f9", "最高人民法院关于适用《中华人民共和国反不正当竞争法》若干问题的解释", "反不正当竞争法", "12", 2, 1⟩,
  ⟨"fd942a63ecfc", "最高人民法院关于适用《中华人民共和国反不正当竞争法》若干问题的解释", "反不正当竞争法", "17", 4, 1⟩,
  ⟨"3952789b1051", "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "民事诉讼法", "244", 2, 1⟩,
  ⟨"fe5ea38b9457", "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "民事诉讼法", "244", 2, 1⟩,
  ⟨"c41261aa6b0a", "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "民事诉讼法", "245", 2, 1⟩,
  ⟨"0fe587c187a4", "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "民事诉讼法", "252", 2, 1⟩,
  ⟨"59782a79ea90", "最高人民法院关于适用刑事诉讼法第二百二十五条第二款有关问题的批复", "刑事诉讼法", "225", 2, 1⟩
]

def danglingParaWitnesses : List DanglingParaWitness := danglingParaWitnesses_chunk_0 ++ (danglingParaWitnesses_chunk_1)

/-- Every proved out-of-range paragraph citation exceeds the target article's actual paragraph count. -/
theorem all_dangling_para_verified :
    danglingParaWitnesses.all (fun w => w.actualParas < w.citedPara) = true := by
  unfold danglingParaWitnesses
  have h0 : (danglingParaWitnesses_chunk_0).all (fun w => w.actualParas < w.citedPara) = true := by decide
  have h1 : (danglingParaWitnesses_chunk_1).all (fun w => w.actualParas < w.citedPara) = true := by decide
  exact list_all_append h0 (h1)

def numberingGapWitnesses : List NumberingGapWitness := [
]

/-- Every proved numbering gap skips at least one integer article number. -/
theorem all_numbering_gaps_verified :
    numberingGapWitnesses.all (fun w => w.prevBase + 1 < w.nextBase) = true := by decide

def punctuationWitnesses : List PunctuationWitness := [
  ⟨"2706c09569a5", "最高人民法院、最高人民检察院关于执行《中华人民共和国刑法》确定罪名的补充规定（七）", 3, 2⟩,
  ⟨"98578d6ef7de", "最高人民法院关于审理涉及农村集体土地行政案件若干问题的规定", 2, 1⟩,
  ⟨"df3967a02743", "最高人民法院关于生态环境侵权案件适用禁止令保全措施的若干规定", 43, 42⟩,
  ⟨"8a38c258436b", "最高人民法院关于综合治理类司法建议工作若干问题的规定", 9, 10⟩
]

/-- Every proved delimiter imbalance has strictly unequal opening and closing counts. -/
theorem all_punctuation_imbalances_verified :
    punctuationWitnesses.all (fun w => w.leftCount != w.rightCount) = true := by decide

end CnLaw.Generated.JudicialInterpAudit
