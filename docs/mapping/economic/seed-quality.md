---

## 种子法：假、劣种子认定、并处罚款与吊证

[《中华人民共和国种子法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2023/art_3c122cd0aad3449ba5db0d64302f43c4.html)（`cn_05_031`）2021-12-24 第三次修正，[修正决定自 2022-03-01 施行](https://www.forestry.gov.cn/c/www/gkzcfgdt/105300.jhtml)。第48条及第74、75条第1款与 `lexifina/china-law@8cfb75cf` 逐款核对，合并分项换行后文字、标点一致。模块与命名空间为 `CnLaw.Semantics.Economic.SeedLaw.Quality`。

第48条第2、3款分别用 `fakeMapping`、`inferiorMapping` 对照四项和三项认定条件，`classify` 直接使用两份清单。下文合成对照采用匿名 Lean 示例。

| 条款 | 判断范围 | 公开定理 |
| --- | --- | --- |
| 第48条 | 非种子冒充、品种冒充、种类或品种与标签不符、无标签，任一项成立即命中假种子。低于国家标准、低于标签指标或带有国家规定的检疫性有害生物，任一项成立即命中劣种子。两组独立，事实待查保留未定。 | `fake_iff`、`inferior_iff`、`label_quality_only` |
| 第74、75条第1款 | 违法货值不足2万元，假、劣分别罚2万至20万元、1万至10万元。达到2万元分别罚货值10至20倍、5至10倍。闭区间端点随货值不下降，交集从2万至10万元变为货值10倍一个点。 | `fixed_bands`、`multiple_bands`、`ordered_monotone`、`common_fine_iff` |
| 同上 | 生产经营相应种子触发责令停止生产经营、没收违法所得和种子、并处罚款。假种子触发吊证，劣种子另需情节严重才吊证。未确认生产经营或类别、货值未知时不输出相应罚款区间。 | `fines_iff`、`no_range_iff`、`revocation_iff`、`no_activity` |

**合成对照。** 货值以分计，0、1、1,999,999 均在固定档。生产经营无标签且低于国家标准的同批种子，货值 2,000,000 分时，两组候选区间分别为 [20000000, 40000000] 和 [10000000, 20000000] 分。增加1分后分别为 [20000010, 40000020] 和 [10000005, 20000010] 分。货值待查仍可判断吊证条件。待复核同一违法行为的认定、择罚与情节严重的证据。模型不相加罚款，不处理一般减免、吊证可执行性及第2款任职限制，未认定立法缺陷。

**既有成果补登记。** 每个定理仅登记一次，跨条定理选一个主条号，相关条款在此并列。

- [#1771](https://github.com/lean-cn-law/lean-cn-law/pull/1771) `CnLaw.Semantics.Administrative.FixedFines.Economic` 中 `SeedTesting` 的 `admissible_iff`、`edges1`、`edges2`、`common_positive_iff` 核对第71条第1款机构与责任人员罚款及共同端点。
- [#1718](https://github.com/lean-cn-law/lean-cn-law/pull/1718) `CnLaw.Findings.NationalAudit.Economic` 的四条初筛线索仍待法学复核。第21至23条撤销后销售限制（登记22）`seedLaw_art21_art22_registered_defect_no_sale_ban`，第30、32条强制许可与书面同意（登记32）`seedLaw_art30_art32_compulsory_license_blocked`，第37、40条农民免证与标签编号（登记40）`seedLaw_art37_art40_exempt_farmer_label_impossibility`，第82条未采种时零货值（登记82）`seedLaw_art82_zero_seed_value_collapses`。补录不确认个案结论或修法建议。
