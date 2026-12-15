# Constitution coverage worksheet

This is a staged plan, not proof that the whole Constitution or every historical edition is complete. NormVerify generates actual article conclusions; institutional layout and historical limits are recorded below.

Use the Constitution as amended on 11 March 2018. For each article, paragraph and item, record the source location, extracted Norm, hand-written model and checked proof separately. “Pending” means this worksheet has yet to assess that entry. For principles and interpretive material, retain the source and identify any judgment the reader must supply.

| Scope | Source anchors | Extracted Norms | Hand-written semantics | Checked proofs |
| --- | --- | --- | --- | --- |
| Preamble | Locate each passage | Pending | Distinguish historical narrative, principles and interpretive context | Identify provable questions |
| I. General Principles (Arts. 1–32) | Review each item | Pending | Distinguish principles, institutions and express conditions | Pending |
| II. Fundamental Rights and Duties of Citizens (Arts. 33–56) | Review each item | Art. 34 pilot; remainder pending | Pending | Art. 34 pilot checks the extracted category only |
| III. State Institutions (Arts. 57–140) | Art. 67 items 1 and 4; Art. 89 item 18 | Actor, power and quotation checked for each | Art. 67(4) maps to statutory interpretation; Art. 67(1) retains constitutional interpretation and supervision. Art. 89(18) uses a separate grant. | ConstitutionAuthority checks all three; the grant witness fixes matter, territory and date |
| IV. National Flag, National Anthem, National Emblem and Capital (Arts. 141–143) | Review each article | Pending | Start with descriptive provisions | Pending |

## Historical comparison for supervision commissions (Arts. 123–127)

1. Identify both editions and the amendment. The national snapshot checked in this fixture is the 2018 text. Historical claims require direct comparison with the previous text.
2. Art. 124 distinguishes national and local commissions. Record institutional identity, the date duties began, the director’s term and any limit on consecutive terms separately.
3. The final paragraph assigns organization and powers to legislation. For each measure, verify the applicable statute, jurisdiction, persons covered and duration. The national catalogue lists the 2024 revision of the Supervision Law, effective 1 June 2025. A 2018 case requires the law in force at the time.
4. Distinguish verified evidence, missing evidence and contrary evidence when assessing institutional continuity, authority for a measure and retrospective application.

[2018 Constitution](https://www.cac.gov.cn/2018-03/22/c_1122572643.htm) · [Amendment, Art. 52](https://www.mofcom.gov.cn/xxgcxjpxsdzgtsshzysx/zywj/art/2018/art_c2bf29a9e72f4195bf3ad28870bc8a95.html) · [中文工作表](../../../topics/constitutional/constitution-coverage-plan.md)


## Institutional layout and historical limits

Keep shared cross-edition rules within one topic rather than copying year-specific modules. `Constitution/Editions.lean` owns edition identity and pinned-text access, not every provision change. `GeneralPrinciples/` contains organization principles and administrative divisions. The NPC, State Council and local-organ subdirectories contain their source-bound models; cross-institution relations remain at `StateInstitutions/`. Legislative signature rules live under `Constitutional/Legislation/Promulgation.lean` and reuse the office defined by the Constitution. Shared concepts and generic holding evidence do not define named statutory offices.

The import audit found no internal Constitution cycle or direct ordinary-model import of national Norms, NormVerify or generated verification entries. The current grouping is coherent; this batch does not rename public modules merely to reorganize paths.

Historical modules cover specific changes, including the 1954 National Defence Council and Supreme State Conference, selected 1975/1978 central powers, and the people's committees, revolutionary committees and 1979 local-organ changes. This is not exhaustive institutional coverage of each historical Constitution. Distinguish deterministic amendment reconstructions (including 1979, 1980, 1988, 1993 and 1999) from independently pinned consolidated texts. Source text, specific models, actual structured Norms and verified comparisons are separate coverage layers; historical text witnesses do not establish historical Norm agreement.


## Qualifier and expansion review candidates

This manual inventory is a review aid, not an automatic defect classifier or keyword CI gate. Relevant families include appropriate/substantial quantities (59, 122); exemplary conduct, close contact and effort (76); autonomous action (117–119); independent and lawful exercise (91, 109, 127, 131, 136); mutual relations (127, 140); necessity and partial adjustment (67(5)); important/major matters (67(15), 90/104); inappropriate decisions and measures fitting ethnic characteristics (99); all/each, inclusive boundaries and strict majorities; and open enumeration or other powers (62, 67, 89, 111, 122). Legitimate/lawful interests in 89(12) require their own beneficiary and interest evidence. Accuracy/effectiveness in 140 are modeled purposes, not guaranteed outcomes.

Direct exemplary compliance is modeled, but whether the modifier also scopes over secrecy in 76 remains a separate interpretation question. Autonomous decision ownership does not remove national planning, local scope, supervision or other statutory procedures. The literal phrase 自由地 does not occur in the pinned 2018 text; a public free manner label is expressible but has no invented statutory witness or default unqualified permission.

Unresolved readings or assessments should become versioned review points containing the text, model, question and supporting/opposing evidence. Reuse #1966 rather than building another workbench. This is formalization-fidelity review, separate from statutory-defect screening; this inventory does not claim workbench ingestion or automatic routing is already connected.

### Companion-statute verification boundary

Legislation Law (2023) Article 28 checks passage, signature and publication with their actors against real national Norm data. Article 47 retains the complete official quotation, while `CnLawNational.N.Constitutional.S035.Part001.i_77` lacks its final full stop. The actual quotation diagnosis fails separately from passing structured fields and mutations; Article 47 is not credited as an automatic strict pass or given an author-approved waiver. The reviewed identity link between `legislation_law` and `cn_02_035` preserves exact editions, effective dates and separate body digests. It does not assert identical full texts.

Historical location checks distinguish complete paragraphs from unique excerpts. The six Article 104 supervision excerpts are not complete-article models or historical Norms. Existing complete-paragraph checks remain strict; missing indices, overlapping duplicates and excerpts passed off as complete paragraphs fail.
