"""Check suggested names against district directory HTML saved as <map id>.html.
Usage: python3 tools/office283.py DIRECTORY. Never promotes a suggestion.
"""
import html
import json
from pathlib import Path
import re
import sys
import unicodedata


def canonical(text):
    text = unicodedata.normalize("NFC", text.lower().replace("ı", "i").replace("\u0307", ""))
    text = re.sub(r"\bky\.", "köyü ", text)
    text = re.sub(r"\b(?:mh|mah)\.", "mahallesi ", text)
    text = re.sub(r"\b(?:mrk|mrkz|merkz)\.", "merkez ", text)
    text = re.sub(r"\b(?:c\.|cami)$", "camii", text)
    return " ".join(text.split())


def check(page, name, locality):
    # Ignore staff names and other cells. Count alternative mosques in the same locality.
    lines = {canonical(html.unescape(s).strip()) for s in re.split("<[^>]+>", page)}
    possible = {s for s in lines if s.startswith(canonical(locality) + " ") and s.endswith(" camii")}
    return possible == {canonical(name)}


if __name__ == "__main__":
    root = Path(sys.argv[1])
    changes = json.loads(Path("public/atlas/updates142.json").read_text())
    failed = []
    for key, item in changes.items():
        if "office283" not in item:
            continue
        path = root / (key + ".html")
        if not path.exists() or not check(path.read_text(errors="ignore"), item["hint"], item["locality278"]):
            failed.append(key)
    print("Review needed", failed)
    sys.exit(bool(failed))
