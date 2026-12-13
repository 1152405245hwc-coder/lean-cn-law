## 宪法国家机构、职权归属和任期

本批采用1982年12月4日通过、2018年3月11日修正的宪法文本。2018年修正案第52条新增监察委员会一节，并调整法院条款编号。[宪法全文](https://www.cac.gov.cn/2018-03/22/c_1122572643.htm) · [修正案](https://www.cac.gov.cn/2018-03/11/c_1122521245.htm)

| 条项 | 可复用声明 | 调用者须另核的事实 |
| --- | --- | --- |
| 第57–58条 | `isStandingOrganOf` 核对常设机关关系，`stateLegislativePower_iff` 核对国家立法权的两个行使机关。 | 具体行权程序。 |
| 第59–60条 | `electingUnits`、`minorityRepresentationSupported`、`ordinaryElectionTimely`、`mayExtendTerm_iff` 和 `electionAfterEmergency` 核对组成、代表名额证据、选举时点及三分之二表决。 | 逐族评估名额，核定日期、非常情况致选举不能及常委会全体组成人员票数。表决门槛仅见于原文引句。 |
| 第61–62条 | `proposalGround_iff` 核对五分之一代表提议；`presidiumMayChair` 核对本次会议主席团的选举；`Function.holder` 对应第62条第七项全国人大选举国家监察委员会主任。 | 核定代表总数、提议人数及当次会议的选举事实。第62条其余职权另核。 |
| 第62条第一至三项、第64条 | `LegislativePowers.holder`、`amendmentProposal`、`adoptedByVote` 核验修宪、监督实施与基本法律制定修改的主体、修宪提议及两类表决。 | 基本法律分类、提议事实、全体代表人数及实际票数另核。 |
| 第62条第四至九项、第63条第一至六项 | `Personnel.selection`、`Personnel.removal` 核验14类职务的选举、依提名决定人选及罢免。总理、其他所列国务院职务、中央军委其他组成人员分别由国家主席、总理、军委主席提名。 | 候选人、实际提名、表决及后续任免程序另核。 |
| 第62条第十至十六项 | `ListedPowers.listed` 按动作与事项区分六项明列职权；`otherPower` 按个案评估“应当由最高国家权力机关行使”的其他职权。 | 核定决定的作出机关及不适当性、具体事项分类、行权程序，或对兜底事项的独立依据。 |
| 第65、66条 | `StandingCommitteeTerm.sameTerm`、`outgoingContinues` 与 `withinConsecutiveLimit` 对照四类组成人员、与全国人大相同的届期、换届行权终点及委员长和副委员长的连续任期限额。 | 本届人大届期、下届人大选出新常委会的事实与连续任职记录须另核。 |
| 第67条第1、4项 | `holdsArt67Function_iff` 核对行使机关；`statutoryInterpretation_iff` 区分解释法律与解释宪法、监督宪法实施。 | 具体文件的程序、施行日期与法律效力。 |
| 第89条第18项 | `assessArt89Grant` 按决定编号、授予者、受领者和请求机关核验并保留内核理由；`art89AdjustmentEvidence` 接受内核针对特定事项、地域和日期核定的调整或暂停结果，核对授予机关与国务院身份。`art89OtherPower_established_iff` 刻画正面证据条件。 | 输入的授权决定和适用事实须有依据；缺证时保留待定。可用其他经核定的授权路径提供证据。 |
| 第124条 | `amendmentDateBoundary`、`courtRenumbering` 核对两版首款地址；`nationalTerm_iff`、`localTerm_iff` 将主任每届任期与本级人大届期相联。国家主任另受连续两届上限约束。 | 任职记录、连续届数、人大任期及具体监察措施的法源。通过本条任期条件只说明符合这一项条件。 |
| 第101条 | `governmentAuthority_iff` 核对本级政府明列正副职的机关及本级条件；`judicialOffices` 比较2004与2018两版监察委员会主任的新增；`procuratorApproval_iff` 区分检察长选举、罢免后上级提请与该级人大常委会批准。 | 真实身份、层级、选举罢免及批准事实；历史结构化Norm待核验，不由未列出推论其他法律禁止。 |

公开模块为 `CnLaw.Semantics.Constitution.StateInstitutions.InstitutionalPowers` 和 `CnLaw.Semantics.Constitution.StateInstitutions.SupervisionCommissions`。抽取对照单独运行 `lake build CnLaw.Generated.NormVerify`。

第59–62条使用 `CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.Congress`。对照模块 `CnLaw.Generated.NormVerify` 使用通用接口 `CnLawNormVerify.Comparison`。运行 `lake build CnLaw.Generated.NormVerify` 核验全部用例。[版本与章节覆盖表](../../../corpus/constitution-history/COVERAGE.md)
