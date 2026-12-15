## 非机动车借道试点

本试点采用 2021 年道路交通安全法第 57 条第 1 款第 2 句分号前的分句，并验证 2017 年实施条例第 70 条第 2 款。模型单独评估四项规则：有非机动车道时的车道内通行义务、因占用无法通行时在受阻段借用相邻机动车道的许可、驶过该段后迅速驶回的义务，以及机动车在受阻段遇到该次借道时的减速让行义务。「迅速」保留为义务用语。“遇此情况”在试点中采用普通路段受阻段内的限定情形。事实未知时保留待定，路口和特殊管制另行评估。[语义模块](../../../CnLaw/Semantics/Administrative/RoadTraffic/Borrowing.lean) · [条例原文](https://xzfg.moj.gov.cn/front/law/detail?LawID=75)

两组边界输入共用同一受阻路段、车道条件和借道事实，仅机动车是否遇到该次借道不同。Z3 搜索第一组输入，Lean 复核两组的借道许可与减速让行义务。该对照的结论限于第 70 条第 2 款的对应规则。路口优先关系和规则之间的合并评价需要相应法源与事实。[Lean 边界见证](../../../CnLaw/Semantics/Administrative/RoadTraffic/Borrowing.lean)

全国目录仅登记[道交法第57条](https://jtgl.beijing.gov.cn/jgj/jgxx/flfg/fl/205308/index.html)中车道可用时的义务。条例第70条第2款未在全国法律目录中单列。无非机动车道的分支及优先关系留待后续核验。复现命令为 `python -m unittest discover -s scripts/tests -p test_traffic_borrowing.py` 和 `lake build CnLaw.Semantics.Administrative.RoadTraffic.Borrowing`.
