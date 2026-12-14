# 从实务回查法条模型 · 18 条反证与适用条件

2026-12-14 · laazy 整理，AI 参与 · [检索方法](../../../docs/review/practice.md) · [逐题检索式](queries.jsonl) · [原始台账](https://github.com/lean-cn-law/lean-cn-law/blob/8b1bc10459b28039e39d12d66e1c251141e7d16d/results/unified_defects_ledger.json)

先看两条能检验程序是否走得通的材料。长治市文旅局实际按旅游法第99条处罚了未履行报告义务的旅行社。最高检公开记录显示，省监狱管理局作出了收监决定并已执行。两案均不足以证明当事人曾有意利用条文缺口。

本组从 [#2071](https://github.com/lean-cn-law/lean-cn-law/pull/2071) 的待精读清单中取题。按短编号查找，题目和证明以原台账为准。检索全国公开网页，不限案件年份，优先政府部门、法院、检察院公开材料。另查地方实施办法、修法决定和申报口径。检索式记录案例和规范两个方向，同一问题可另按机关名、条号和文号追查。库内链接只用于定位版本，不能据文件日期推断施行日。

未取得完整决定书时按公开通报或索引摘要注明可核范围。未经说明的后续复议、诉讼、生效和执行情况均未核实。其余题未核到事实与结果均匹配的利用案例。文中数字为题设复算或通报记录，未穷尽商业库和未公开文书。请独立法学复核者判断各条末尾的问题。本次不登记认领、投票或处置，不替代既有研究者的工作，不变更模型或台账。

## 《旅游法》第99条 · `7b7519b9fd0e`

[原题](https://lean-cn-law.com/review.html#7b7519b9fd0e) · [讨论入口](https://github.com/lean-cn-law/lean-cn-law/issues/445) · [库内文本](https://github.com/lean-cn-law/cn-law-files/blob/c1ce140a74022bc0a52bffcd4c327a38954f4a6d/corpus/%E6%B3%95%E5%BE%8B/%E4%B8%AD%E5%8D%8E%E4%BA%BA%E6%B0%91%E5%85%B1%E5%92%8C%E5%9B%BD%E6%97%85%E6%B8%B8%E6%B3%95/versions/2018-10-26.md#L473) · [原模型](https://github.com/lean-cn-law/lean-cn-law/blob/8b1bc10459b28039e39d12d66e1c251141e7d16d/CnLaw/Findings/NationalAudit/Economic.lean#L124)

**待检验**　第55条没有报告义务，导致第99条不能启动。

**直接反例**　2018年修正文本第55条确有出入境旅游特定报告义务。文旅部2025年6月通报案例一中，2024年12月游客擅自分团、脱团，旅行社未及时报告。长治市文旅局援引第55、99条，罚旅行社5000元、法定代表人2000元。同页案例三另按第36、96条处理领队问题。

**证据边界**　题面指向第36条，模型却把第55条映射成安全警示并拟改引第81条。第81条涉及突发事件等另一场景。通报未附决定号及救济结果，不证明全部未报告行为都可罚。

**请复核**　是否撤回第55条无报告义务的前提，并另查第81条的责任？

[法律](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_55b4bbc9a30547a9912e7ed61ffa7e20.html) · [长治案例一及太原案例三](https://www.mct.gov.cn/wlbphone/wlbydd/xxfb/qglb/sx/202506/t20250613_960563.html)

## 《刑事诉讼法》第268条 · `433a7671df60`

[原题](https://lean-cn-law.com/review.html#433a7671df60) · [讨论入口](https://github.com/lean-cn-law/lean-cn-law/issues/449) · [库内文本](https://github.com/lean-cn-law/cn-law-files/blob/c1ce140a74022bc0a52bffcd4c327a38954f4a6d/corpus/%E6%B3%95%E5%BE%8B/%E8%AF%89%E8%AE%BC%E4%B8%8E%E9%9D%9E%E8%AF%89%E8%AE%BC%E7%A8%8B%E5%BA%8F%E6%B3%95/%E4%B8%AD%E5%8D%8E%E4%BA%BA%E6%B0%91%E5%85%B1%E5%92%8C%E5%9B%BD%E5%88%91%E4%BA%8B%E8%AF%89%E8%AE%BC%E6%B3%95/versions/2018-10-26.md#L1417) · [原模型](https://github.com/lean-cn-law/lean-cn-law/blob/8b1bc10459b28039e39d12d66e1c251141e7d16d/CnLaw/Findings/NationalAudit/CriminalProcedural.lean#L453)

**待检验**　省监狱管理机关批准保外就医后，法院以外的主体无法决定收监。

**直接反例**　2020年7月1日起施行的社区矫正法第49条规定提议、决定和交付程序，决定机关收到建议后30日内作决定。最高检第三十三批指导性案例中，2020年10月20日金山区司法局发出建议，10月30日山东省监狱管理局作决定，11月2日已收监。

**证据边界**　案中是社区矫正监督。三日期分别是发出、决定、执行，不能据发出日确定收件日。未取得独立决定书，不能外推到其他执行阶段。

**请复核**　是否把刑诉法第268条字面模型与社区矫正阶段的配套程序分开？

[社区矫正法](https://www.spp.gov.cn/spp/zdgz/201912/t20191229_451422.shtml) · [最高检第三十三批监督结果](https://www.spp.gov.cn/spp/jczdal/202202/t20220214_544449.shtml) · [陕西另案](https://www.spp.gov.cn/zdgz/202408/t20240811_662884.shtml)

## 《个人所得税法》第2条、第3条 · `532aaf0e8b05`

[原题](https://lean-cn-law.com/review.html#532aaf0e8b05) · [讨论入口](https://github.com/lean-cn-law/lean-cn-law/issues/445) · [库内文本](https://github.com/lean-cn-law/cn-law-files/blob/c1ce140a74022bc0a52bffcd4c327a38954f4a6d/corpus/%E6%B3%95%E5%BE%8B/%E4%B8%AD%E5%8D%8E%E4%BA%BA%E6%B0%91%E5%85%B1%E5%92%8C%E5%9B%BD%E4%B8%AA%E4%BA%BA%E6%89%80%E5%BE%97%E7%A8%8E%E6%B3%95/versions/2018-08-31.md#L34) · [原模型](https://github.com/lean-cn-law/lean-cn-law/blob/8b1bc10459b28039e39d12d66e1c251141e7d16d/CnLaw/Findings/NationalAudit/Economic.lean#L545)

**待检验**　非居民四项所得不属于居民综合所得，因此无税率。

**附表补足**　2019年起适用的个税法税率表一注2明列四项并按月换算。沿用题设非居民身份，另假设当月境内工资30000元全部应税且无协定减免，减5000元后25000元，按20%减速算扣除1410元得3590元。按3000×3%＋9000×10%＋13000×20%复算相同。

**证据边界**　仅复算工资。劳务报酬、稿酬、特许权使用费按次计算收入额，不能照搬工资扣除。未获因主张没有税率而免税的决定。

**请复核**　是否把附表及其注释纳入税率查找？

[法律附表](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_901ca8faba104739bbf54e22483e6079.html) · [税务总局口径](https://www.chinatax.gov.cn/chinatax/n810219/n810744/n3752930/n3752974/c23755975/content.html) · [广东税务问题10](https://guangdong.chinatax.gov.cn/gdsw/gzsw_kcxz/2020-04/28/f1da163d6c3b49a688a7d20bc97d5504/files/1b26da79262e43e7ad9553e02354db41.pdf#page=38)

## 《契税法》第2条、第4条、第5条 · `fdfab4223b8e`

[原题](https://lean-cn-law.com/review.html#fdfab4223b8e) · [讨论入口](https://github.com/lean-cn-law/lean-cn-law/issues/445) · [库内文本](https://github.com/lean-cn-law/cn-law-files/blob/c1ce140a74022bc0a52bffcd4c327a38954f4a6d/corpus/%E6%B3%95%E5%BE%8B/%E4%B8%AD%E5%8D%8E%E4%BA%BA%E6%B0%91%E5%85%B1%E5%92%8C%E5%9B%BD%E5%A5%91%E7%A8%8E%E6%B3%95/versions/2020-08-11.md#L29) · [原模型](https://github.com/lean-cn-law/lean-cn-law/blob/8b1bc10459b28039e39d12d66e1c251141e7d16d/CnLaw/Findings/NationalAudit/Economic.lean#L750)

**待检验**　有价入股不属于买卖，所以无法确定契税计税依据。

**配套规则**　国家税务总局公告2021年第25号第二项对作价投资等应交付经济利益的转移，明确参照有偿交易口径。原题1000万元作价换股，应先确认对应的不含增值税成交价格。

**证据边界**　划转、奖励等无对价情形另行处理。还需排除重组优惠、价格明显偏低且无正当理由等情形。税务解读没有提供实缴凭证。

**请复核**　原题能否保留为法条单读问题并排除无申报路径的推断？

[公告第二项](https://fgk.chinatax.gov.cn/zcfgk/c100012/c5194991/content.html) · [税务部门解读第三问](https://www.chinatax.gov.cn/chinatax/n810341/n810760/c5168490/content.html)

## 《车辆购置税法》第6条 · `ebd9be5dfbbc`

[原题](https://lean-cn-law.com/review.html#ebd9be5dfbbc) · [讨论入口](https://github.com/lean-cn-law/lean-cn-law/issues/445) · [库内文本](https://github.com/lean-cn-law/cn-law-files/blob/c1ce140a74022bc0a52bffcd4c327a38954f4a6d/corpus/%E6%B3%95%E5%BE%8B/%E4%B8%AD%E5%8D%8E%E4%BA%BA%E6%B0%91%E5%85%B1%E5%92%8C%E5%9B%BD%E8%BD%A6%E8%BE%86%E8%B4%AD%E7%BD%AE%E7%A8%8E%E6%B3%95/versions/2018-12-29.md#L37)

**待检验**　自产无同类售价、受赠无价格凭证均无法计税。

**部分覆盖**　财政部、税务总局公告2019年第71号第四项对自产自用无同类售价明确采用组成计税价格。无消费税时按成本乘以一加成本利润率，涉及消费税须另计。

**证据边界**　税务总局2019年7月29日答复对受赠仍指向凭证。查不到凭证替代规则不等于无法核定，未见拒绝申报的个案。

**请复核**　是否拆出受赠无凭证分支，另查征管核定条件？

[公告第四项](https://fgk.chinatax.gov.cn/zcfgk/c102416/c5194873/content.html) · [税务总局答复](https://www.chinatax.gov.cn/n810356/n3255681/c4553945/content.html)

## 《农村土地承包经营纠纷调解仲裁法》第34条、第35条 · `7f8ca615efe8`

[原题](https://lean-cn-law.com/review.html#7f8ca615efe8) · [讨论入口](https://github.com/lean-cn-law/lean-cn-law/issues/449) · [库内文本](https://github.com/lean-cn-law/cn-law-files/blob/c1ce140a74022bc0a52bffcd4c327a38954f4a6d/corpus/%E6%B3%95%E5%BE%8B/%E4%B8%AD%E5%8D%8E%E4%BA%BA%E6%B0%91%E5%85%B1%E5%92%8C%E5%9B%BD%E5%86%9C%E6%9D%91%E5%9C%9F%E5%9C%B0%E6%89%BF%E5%8C%85%E7%BB%8F%E8%90%A5%E7%BA%A0%E7%BA%B7%E8%B0%83%E8%A7%A3%E4%BB%B2%E8%A3%81%E6%B3%95/versions/2009-06-27.md#L229) · [原模型](https://github.com/lean-cn-law/lean-cn-law/blob/8b1bc10459b28039e39d12d66e1c251141e7d16d/CnLaw/Findings/NationalAudit/CriminalProcedural.lean#L507)

**待检验**　被申请人反请求后，原申请人缺席导致无法终止也无法裁决。

**配套规则**　2010年1月1日起施行的农村土地承包经营纠纷仲裁规则第37条第2款允许对反请求缺席裁决。前提是原申请人经书面通知后无正当理由不到庭，或者未经许可中途退庭。

**证据边界**　未通知、有正当理由或仅有原请求时不能直接套用。未检到事实完整的公开裁决书，不能把裁决权限当作已经行使。

**请复核**　仲裁规则是否覆盖原题书面通知后无故缺席的全部条件？

[农业部国家林业局令2010年第1号](https://www.forestry.gov.cn/c/www/gkbmgz/300092.jhtml)

## 《监察法》第25条 · `4932c2739911`

[原题](https://lean-cn-law.com/review.html#4932c2739911) · [讨论入口](https://github.com/lean-cn-law/lean-cn-law/issues/442) · [库内文本](https://github.com/lean-cn-law/cn-law-files/blob/c1ce140a74022bc0a52bffcd4c327a38954f4a6d/corpus/%E6%B3%95%E5%BE%8B/%E4%B8%AD%E5%8D%8E%E4%BA%BA%E6%B0%91%E5%85%B1%E5%92%8C%E5%9B%BD%E7%9B%91%E5%AF%9F%E6%B3%95/versions/2024-12-25.md#L191)

**待检验**　24小时送至留置场所后，管护无期限且无法转换。

**配套规则**　2025年6月1日起施行的监察法实施条例第118至120条以宣布为起点，原则上不超过7日，复杂疑难且符合审批等条件时可延1至3日。期满解除，另有变更责令候查、转留置程序。

**证据边界**　24小时对应送至场所。最长7＋3日须满足延长条件。没有取得可独立核查的个案时间表，未判断个案是否合法或有无定期审查。

**请复核**　是否单列期限、解除转换、定期审查三项命题？

[条例第118至120条](https://www.pdsjjw.gov.cn/sitesources/lysjwjcw/page_pc/xsqjw/ycx/djfg/articled750d281f9c74fa49e4b272aa9f65fe5.html) · [解除和转换](https://www.yudu.gov.cn/ydxxxgk/c145187evmc/202607/1d408ba6a3ef4cbe8169cca67ffbf9a9.shtml)

## 《保守国家秘密法》第20条、第24条 · `97f03b48ff68`

[原题](https://lean-cn-law.com/review.html#97f03b48ff68) · [讨论入口](https://github.com/lean-cn-law/lean-cn-law/issues/444) · [库内文本](https://github.com/lean-cn-law/cn-law-files/blob/c1ce140a74022bc0a52bffcd4c327a38954f4a6d/corpus/%E6%B3%95%E5%BE%8B/%E4%B8%AD%E5%8D%8E%E4%BA%BA%E6%B0%91%E5%85%B1%E5%92%8C%E5%9B%BD%E4%BF%9D%E5%AE%88%E5%9B%BD%E5%AE%B6%E7%A7%98%E5%AF%86%E6%B3%95/versions/2024-02-27.md#L125) · [相关建模 PR](https://github.com/lean-cn-law/lean-cn-law/pull/1930) · [原模型](https://github.com/lean-cn-law/lean-cn-law/blob/8b1bc10459b28039e39d12d66e1c251141e7d16d/CnLaw/Findings/NationalAudit/Administrative.lean#L791)

**待检验**　只标日期或条件的事项，时间到达或条件成就后仍无自行解密依据。

**配套规则**　2025年5月1日起施行的国家秘密定密管理规定第43条回应时间和条件分支。解密暂行办法第11条还涉及未延长期限。对照题设2025年底到期，须核是否存在有效延长。

**证据边界**　仅查公开制度，未核真实事项。2024年作出决定和2025年到期须分别处理。与PR #1930的建模工作交叉，本记录只补规范及期间。

**请复核**　如何区分时间届至、条件成就与明标期限届满的审核要求？

[定密管理规定](https://www.gjbmj.gov.cn/n1/2025/1212/c461457-40623278.html) · [解密暂行办法](https://www.gjbmj.gov.cn/n1/2025/1212/c461456-40623363.html)

## 《现役军官法》第54条 · `77743d706c5e`

[原题](https://lean-cn-law.com/review.html#77743d706c5e) · [讨论入口](https://github.com/lean-cn-law/lean-cn-law/issues/444) · [库内文本](https://github.com/lean-cn-law/cn-law-files/blob/c1ce140a74022bc0a52bffcd4c327a38954f4a6d/corpus/%E6%B3%95%E5%BE%8B/%E4%B8%AD%E5%8D%8E%E4%BA%BA%E6%B0%91%E5%85%B1%E5%92%8C%E5%9B%BD%E7%8E%B0%E5%BD%B9%E5%86%9B%E5%AE%98%E6%B3%95/versions/2000-12-28.md#L331) · [原模型](https://github.com/lean-cn-law/lean-cn-law/blob/8b1bc10459b28039e39d12d66e1c251141e7d16d/CnLaw/Findings/NationalAudit/Administrative.lean#L308)

**待检验**　2000年首次制定却规定1989年施行，必然溯及既往。

**修法沿革**　沿革载1988年通过、1994年修正、2000年再修正。2000年12月28日主席令第43号公布的是修改决定，自公布日起施行。

**证据边界**　原条例的施行条、修改决定生效日和重新公布日不能合并。未见仅凭第54条将新增义务追溯至1989年的裁判。

**请复核**　是否应先按行为日还原当时条文，再检验溯及效力？

[沿革](https://tyjrt.jl.gov.cn/gk/zcfg2022/zh_415516/202207/t20220712_8508043.html) · [修改决定](https://zfgb.fujian.gov.cn//7308)

## 《立法法》第110条、第113条 · `8fff04a70ce3`

[原题](https://lean-cn-law.com/review.html#8fff04a70ce3) · [讨论入口](https://github.com/lean-cn-law/lean-cn-law/issues/442) · [库内文本](https://github.com/lean-cn-law/cn-law-files/blob/c1ce140a74022bc0a52bffcd4c327a38954f4a6d/corpus/%E6%B3%95%E5%BE%8B/%E4%B8%AD%E5%8D%8E%E4%BA%BA%E6%B0%91%E5%85%B1%E5%92%8C%E5%9B%BD%E7%AB%8B%E6%B3%95%E6%B3%95/versions/2023-03-13.md#L537) · [原模型](https://github.com/lean-cn-law/lean-cn-law/blob/8b1bc10459b28039e39d12d66e1c251141e7d16d/CnLaw/Findings/NationalAudit/Constitutional.lean#L512)

**待检验**　国家机关提出审查要求后没有反馈途径。

**程序补充**　法规、司法解释备案审查工作办法第48条区分审查要求和审查建议，对前者安排常委会办公厅在审查结束后反馈。

**证据边界**　这份工作办法的公开版本早于2023年立法法修改，仍须核后续决定和现行效力。工作机构的反馈与办公厅反馈不是同一义务。未核到国务院具体收件。

**请复核**　是否将机关、依据层级与反馈对象分开建模？

[工作办法第48条](https://www.njrd.gov.cn/gfxwjbasc_0/flfgzd_66723/202103/t20210302_2835520.html)

## 《城市居民委员会组织法》第19条 · `9d6b91b2a714`

[原题](https://lean-cn-law.com/review.html#9d6b91b2a714) · [讨论入口](https://github.com/lean-cn-law/lean-cn-law/issues/442) · [库内文本](https://github.com/lean-cn-law/cn-law-files/blob/c1ce140a74022bc0a52bffcd4c327a38954f4a6d/corpus/%E6%B3%95%E5%BE%8B/%E4%B8%AD%E5%8D%8E%E4%BA%BA%E6%B0%91%E5%85%B1%E5%92%8C%E5%9B%BD%E5%9F%8E%E5%B8%82%E5%B1%85%E6%B0%91%E5%A7%94%E5%91%98%E4%BC%9A%E7%BB%84%E7%BB%87%E6%B3%95/versions/2025-10-28.md#L139) · [原模型](https://github.com/lean-cn-law/lean-cn-law/blob/8b1bc10459b28039e39d12d66e1c251141e7d16d/CnLaw/Findings/NationalAudit/Constitutional.lean#L369)

**待检验**　五席六人均过半时无人能排定第五席。

**地方补充**　北京实施办法自2026年12月1日起施行。第19条对超额者按得票排序，影响当选的同票再次投票。原例84票两人、83票四人，共500票，二人先入选，仍需在四人中决定余下三席。

**证据边界**　须先核是否同一职位、参选方式和有效投票。不能以北京办法覆盖其他地区或推定再投票不可能同票。未见原票型的实际记录。

**请复核**　模型能否区分未规定排序与有排序但需再投两种状态？

[北京第19及39条](https://www.beijing.gov.cn/zhengce/dfxfg/202608/t20260806_4811451.html)

## 《城市居民委员会组织法》第23条、第24条、第26条、第28条 · `940fa33b7e37`

[原题](https://lean-cn-law.com/review.html#940fa33b7e37) · [讨论入口](https://github.com/lean-cn-law/lean-cn-law/issues/442) · [库内文本](https://github.com/lean-cn-law/cn-law-files/blob/c1ce140a74022bc0a52bffcd4c327a38954f4a6d/corpus/%E6%B3%95%E5%BE%8B/%E4%B8%AD%E5%8D%8E%E4%BA%BA%E6%B0%91%E5%85%B1%E5%92%8C%E5%9B%BD%E5%9F%8E%E5%B8%82%E5%B1%85%E6%B0%91%E5%A7%94%E5%91%98%E4%BC%9A%E7%BB%84%E7%BB%87%E6%B3%95/versions/2025-10-28.md#L159) · [原模型](https://github.com/lean-cn-law/lean-cn-law/blob/8b1bc10459b28039e39d12d66e1c251141e7d16d/CnLaw/Findings/NationalAudit/Constitutional.lean#L362)

**待检验**　居委会全体职务终止便无人主持补选。

**地方补充**　福建2026年5月26日公布施行的选举办法第35条要求两个月内补选，可由居民选举委员会或居民委员会主持。北京第22条列补选会议类型。

**证据边界**　福建主持机关的备选项不等于召集权已经解决。须核选举委员会是否存续、谁召集居民会议。罢免会议代召集规则不能径用于全员缺位。

**请复核**　选举委员会已不存在时可否依法重建并召集？

[福建第35条](https://www.fj.gov.cn/zwgk/flfg/dfxfg/202606/t20260605_7156864.htm) · [北京第22条](https://www.beijing.gov.cn/zhengce/dfxfg/202608/t20260806_4811451.html)

## 《城市居民委员会组织法》第35条、第36条、第38条、第40条、第42条、第43条、第45条、第47条 · `2bea14772f1d`

[原题](https://lean-cn-law.com/review.html#2bea14772f1d) · [讨论入口](https://github.com/lean-cn-law/lean-cn-law/issues/442) · [库内文本](https://github.com/lean-cn-law/cn-law-files/blob/c1ce140a74022bc0a52bffcd4c327a38954f4a6d/corpus/%E6%B3%95%E5%BE%8B/%E4%B8%AD%E5%8D%8E%E4%BA%BA%E6%B0%91%E5%85%B1%E5%92%8C%E5%9B%BD%E5%9F%8E%E5%B8%82%E5%B1%85%E6%B0%91%E5%A7%94%E5%91%98%E4%BC%9A%E7%BB%84%E7%BB%87%E6%B3%95/versions/2025-10-28.md#L225) · [原模型](https://github.com/lean-cn-law/lean-cn-law/blob/8b1bc10459b28039e39d12d66e1c251141e7d16d/CnLaw/Findings/NationalAudit/Constitutional.lean#L390)

**待检验**　镇无街道办事处，主任离任审计无人组织。

**地方补充**　北京第31、38条及甘肃第15、23条分别有审计安排和乡镇履行街道职责的规定。甘肃自2026年5月1日起施行，须是辖有社区的乡镇。

**证据边界**　原题包含审计、投诉、经费等多项，以上只核审计。三元区村委会权益争议属不同主体，不验证本题。

**请复核**　其他地区特别是无对应街道的功能区有何明文承接？

[北京办法](https://www.beijing.gov.cn/zhengce/dfxfg/202608/t20260806_4811451.html) · [甘肃办法](https://www.jyg.gov.cn/fgw/zfxxgk/zc/art/2026/art_3cbdb13e1f664a96ae957b21eea500d1.html) · [村委会对照](https://www.smsy.gov.cn/zfxxgkzl/zfxxgkml/qtyzdgkdzfxx/202502/t20250225_2102884.htm)

## 《公司法》第250条 · `6627d63ba161`

[原题](https://lean-cn-law.com/review.html#6627d63ba161) · [讨论入口](https://github.com/lean-cn-law/lean-cn-law/issues/443) · [库内文本](https://github.com/lean-cn-law/cn-law-files/blob/c1ce140a74022bc0a52bffcd4c327a38954f4a6d/corpus/%E6%B3%95%E5%BE%8B/%E6%B0%91%E6%B3%95%E5%95%86%E6%B3%95/%E4%B8%AD%E5%8D%8E%E4%BA%BA%E6%B0%91%E5%85%B1%E5%92%8C%E5%9B%BD%E5%85%AC%E5%8F%B8%E6%B3%95/versions/2023-12-29.md#L1387) · [原模型](https://github.com/lean-cn-law/lean-cn-law/blob/8b1bc10459b28039e39d12d66e1c251141e7d16d/CnLaw/Semantics/CivilCommercial/Company/LegalLiabilityPenalties.lean#L641)

**待检验**　虚报资本比例罚在小额时可能低于另一分支。

**引文错位**　2024年7月起公司法第250条规定公司虚报额的5%至15%，另列其他欺诈公司固定档与责任人员档。以10万元计，最高1.5万元，低于其他欺诈公司5万元及责任人员3万元两个不同下限。

**证据边界**　台账引文指向第256条清算。陕西裁量基准另有减轻条件。模型含不同主体对照，不可把两个下限互换。没有同情节成对处罚。

**请复核**　是否先纠正引文并把公司对公司、公司对人员分别登记？

[公司法第250条](https://www.samr.gov.cn/xyjgs/flfg/art/2024/art_d4e84936a8a744f8928ac7aec7594345.html) · [陕西基准登记第1项](https://snamr.shaanxi.gov.cn/zfxxgk/zfxxgkzl/zc/xzgfxwj/202611/t20261130_3729654.html)

## 《公司法》第253条 · `76d73783ca0e`

[原题](https://lean-cn-law.com/review.html#76d73783ca0e) · [讨论入口](https://github.com/lean-cn-law/lean-cn-law/issues/443) · [库内文本](https://github.com/lean-cn-law/cn-law-files/blob/c1ce140a74022bc0a52bffcd4c327a38954f4a6d/corpus/%E6%B3%95%E5%BE%8B/%E6%B0%91%E6%B3%95%E5%95%86%E6%B3%95/%E4%B8%AD%E5%8D%8E%E4%BA%BA%E6%B0%91%E5%85%B1%E5%92%8C%E5%9B%BD%E5%85%AC%E5%8F%B8%E6%B3%95/versions/2023-12-29.md#L1393) · [原模型](https://github.com/lean-cn-law/lean-cn-law/blob/8b1bc10459b28039e39d12d66e1c251141e7d16d/CnLaw/Semantics/CivilCommercial/Company/LegalLiabilityPenalties.lean#L887)

**待检验**　抽逃出资比一般未按期出资的罚款低。

**引文错位**　第253条下10万元抽逃额对应0.5万至1.5万元。第252条一般分支为可罚，不能认为一定罚5万元。第253条直接责任人员另有3万元下限，20万元×15%恰等于3万元。

**证据边界**　台账也误取第256条。第253条股东与责任人员比较，不能替代与第252条跨行为比较。变量须固定为同一主体、同类情节，未取得可比决定。

**请复核**　是否把行为分支与责任主体两项假设分列？

[公司法第252至253条](https://www.samr.gov.cn/xyjgs/flfg/art/2024/art_d4e84936a8a744f8928ac7aec7594345.html)

## 《公司法》第256条 · `9f722164421b`

[原题](https://lean-cn-law.com/review.html#9f722164421b) · [讨论入口](https://github.com/lean-cn-law/lean-cn-law/issues/443) · [库内文本](https://github.com/lean-cn-law/cn-law-files/blob/c1ce140a74022bc0a52bffcd4c327a38954f4a6d/corpus/%E6%B3%95%E5%BE%8B/%E6%B0%91%E6%B3%95%E5%95%86%E6%B3%95/%E4%B8%AD%E5%8D%8E%E4%BA%BA%E6%B0%91%E5%85%B1%E5%92%8C%E5%9B%BD%E5%85%AC%E5%8F%B8%E6%B3%95/versions/2023-12-29.md#L1403) · [既有objection](https://github.com/lean-cn-law/lean-cn-law/issues/443#issuecomment-7644016287) · [原模型](https://github.com/lean-cn-law/lean-cn-law/blob/8b1bc10459b28039e39d12d66e1c251141e7d16d/CnLaw/Findings/NationalAudit/CivilCommercial.lean#L360)

**待检验**　清算仅作虚假记载时所有处罚落空。

**主体区分**　第256条公司罚款依隐匿或提前分配财产金额计算。题设账面虚增100万元不等于这两个基数。另有责令改正与直接责任人员1万至10万元罚款。

**证据边界**　即使不能证明公司罚款基数，仍不能排除人员责任。没有仅虚假记载且决定明确零基数的原件。

**请复核**　是否把命题限定为公司的比例罚款计算？

[公司法第256条](https://www.samr.gov.cn/xyjgs/flfg/art/2024/art_d4e84936a8a744f8928ac7aec7594345.html)

## 《矿山安全法》第45条 · `61f9b0af7ddf`

[原题](https://lean-cn-law.com/review.html#61f9b0af7ddf) · [讨论入口](https://github.com/lean-cn-law/lean-cn-law/issues/446) · [库内文本](https://github.com/lean-cn-law/cn-law-files/blob/c1ce140a74022bc0a52bffcd4c327a38954f4a6d/corpus/%E6%B3%95%E5%BE%8B/%E4%B8%AD%E5%8D%8E%E4%BA%BA%E6%B0%91%E5%85%B1%E5%92%8C%E5%9B%BD%E7%9F%BF%E5%B1%B1%E5%AE%89%E5%85%A8%E6%B3%95/versions/2009-08-27.md#L235) · [原模型](https://github.com/lean-cn-law/lean-cn-law/blob/8b1bc10459b28039e39d12d66e1c251141e7d16d/CnLaw/Findings/NationalZ3Discoveries.lean#L479)

**待检验**　收到处罚后第19日申请一定因超过15日被拒。

**期限竞合**　矿山安全法第45条有15日表述。2024年起行政复议法第20条以60日为一般期限，指向超过60日的例外。假定同日起算，第19日确在两端点之间。

**证据边界**　未取得仅据15日拒绝并经后续审查维持的决定。直接起诉、复议及未依法告知需要分别核对。

**请复核**　在旧特别法与新一般法关系下，受理机关应如何处理该申请？

[矿山安全法](https://scjgj.beijing.gov.cn/cxfw/flfgcxfw/qyjgl/202006/t20200621_1929589.html) · [行政复议法](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2024/art_719196b6d7e540dc8adbe8b009933b04.html)

## 《矿产资源法》第67条 · `62a8ac03d6cb`

[原题](https://lean-cn-law.com/review.html#62a8ac03d6cb) · [讨论入口](https://github.com/lean-cn-law/lean-cn-law/issues/447) · [库内文本](https://github.com/lean-cn-law/cn-law-files/blob/c1ce140a74022bc0a52bffcd4c327a38954f4a6d/corpus/%E6%B3%95%E5%BE%8B/%E4%B8%AD%E5%8D%8E%E4%BA%BA%E6%B0%91%E5%85%B1%E5%92%8C%E5%9B%BD%E7%9F%BF%E4%BA%A7%E8%B5%84%E6%BA%90%E6%B3%95/versions/2024-11-08.md#L381) · [既有claim](https://github.com/lean-cn-law/lean-cn-law/issues/447#issuecomment-7643297765) · [原模型](https://github.com/lean-cn-law/lean-cn-law/blob/8b1bc10459b28039e39d12d66e1c251141e7d16d/CnLaw/Findings/NationalZ3Discoveries.lean#L162)

**待检验**　无证采矿在10万元处上限由50万元降至30万元。

**前提收窄**　2025年7月1日起新矿产资源法第67条限采矿权人未取得许可证且拒不改正。9.9万元在固定档，10万、10.1万元的比例上限分别为30万、30.3万元。

**证据边界**　无采矿权须另查第64条。策自然资罚字〔2025〕9号索引引第64条，通海复议材料有旧细则计算，均不能证明第67条实际减罚。

**请复核**　应否补采矿权、许可证与责令改正后的行为三个前置条件？

[新法第64及67条](https://www.mee.gov.cn/ywgz/fgbz/fl/202511/t20251107_1132286.shtml) · [策勒决定](https://www.xjcl.gov.cn/clxrmzf/c118895/202511/8b6efc03a50244899b932eb09a895168.shtml) · [通海对照](https://www.tonghai.gov.cn/thxzfxxgk/tzgg20211122/20260401/1656409.html)
