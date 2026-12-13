"""Replay the five intermediate working texts. Source snapshots are pinned in sources.json."""
import hashlib
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent
DATES = {1979: 19790701, 1980: 19800910, 1988: 19880412, 1993: 19930329, 1999: 19990315}
SOURCES = {r["file"]: r for r in json.loads((ROOT / "sources.json").read_text())}


def source(kind, year):
    key = f"{kind}-{year}.txt"
    data = (ROOT / key).read_bytes()
    assert hashlib.sha256(data).hexdigest() == SOURCES[key]["body_sha256"], key
    return data.decode()


def replace_once(text, old, new):
    assert text.count(old) == 1, old
    return text.replace(old, new, 1)


def amend_1979(text, lines):
    # Each entry names the affected provision and the paragraph position after
    # earlier changes. The surviving former fifth paragraph moves down automatically.
    edits = [(34,1),(34,2),(34,3),(35,2),(35,4),(35,5),(36,3),(36,4),
             (37,1),(37,2),(37,3),(37,4),(38,1),(38,2),(42,3),(43,2),(43,3)]
    numbers = {34:"三十四",35:"三十五",36:"三十六",37:"三十七",38:"三十八",42:"四十二",43:"四十三"}
    quotations = [re.search(r'"(.+)"', line)[1] for line in lines[2:] if '"' in line]
    title, *paragraphs = quotations
    text = replace_once(text, "地方各级人民代表大会和地方各级革命委员会", title)
    rows = text.splitlines()
    for (article, paragraph), new in zip(edits, paragraphs, strict=True):
        start = next(i for i, row in enumerate(rows) if row.startswith("第"+numbers[article]+"条"))
        i = start + paragraph - 1
        if (article, paragraph) == (35,4):
            rows.insert(i, new)
        elif paragraph == 1:
            prefix = re.match(r"^第.+?条\s*", rows[i])[0]
            rows[i] = prefix + new
        else:
            rows[i] = new
    return "\n".join(rows) + "\n"


def replay(text, year):
    lines = source("amendment", year).splitlines()
    if year == 1979:
        return amend_1979(text, lines)
    if year == 1980:
        old, new = re.search(r'第四十五条"(.*?)"修改为"(.*?)"取消', lines[1]).groups()
        return replace_once(text, old, new)
    for line in lines[1:]:
        if '修改为' in line:
            left, right = line.split('修改为', 1)
            old, new = ('\n'.join(re.findall(r'"([^"]+)"', side)) for side in (left, right))
            text = replace_once(text, old, new)
        else:
            new = re.search(r'"(.+)"', line)[1]
            if year == 1988:
                anchor = '国家通过行政管理，指导、帮助和监督个体经济。'
                text = replace_once(text, anchor, anchor + '\n' + new)
            elif year == 1993:
                anchor = '将进一步发挥它的重要作用。'
                text = replace_once(text, anchor, anchor + new)
            else:
                anchor = '第五条　国家维护社会主义法制的统一和尊严。'
                text = replace_once(text, anchor, '第五条　' + new + '\n国家维护社会主义法制的统一和尊严。')
    return text


# In this corpus the four enacting texts and seven resolutions carry these dates.
EDITION_DATES = {1954:19540920, 1975:19750117, 1978:19780305, 1982:19821204,
                 **DATES, 2004:20040314, 2018:20180311}


def edition_at(day):
    return max((year for year, first in EDITION_DATES.items() if first <= day), default=None)


def editions():
    texts = {}
    for year, predecessor in [(1979,1978),(1980,1979),(1988,1982),(1993,1988),(1999,1993)]:
        base = texts[predecessor] if predecessor in texts else source("edition", predecessor)
        text = replay(base, year)
        headings = r'^第[一二三四五六七八九十百〇零]+条'
        article_ids = re.findall(headings, text, re.M)
        assert article_ids == re.findall(headings, base, re.M)
        assert len(article_ids) == (60 if year < 1982 else 138)
        texts[year] = text
    return texts


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--year", type=int, choices=DATES)
    args = parser.parse_args()
    texts = editions()
    if args.year:
        print(texts[args.year], end="")
    else:
        for year, text in texts.items():
            print(DATES[year], hashlib.sha256(text.encode()).hexdigest())
