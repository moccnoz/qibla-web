"""Attach architectural OSM tags only on direct public IDs and matching positions."""
from atlas142 import load,save,km
import json,sys
fields=json.load(open(sys.argv[2]))
facts=load('facts120');rows={r[0]:r for r in load('tr20/index')['r']}
updated={};prior=len(facts)
for k,y,x,t,g in map(json.loads,open(sys.argv[1])):
 r=rows.get(k)
 if not r or r[5]&4 or km(y,x,*r[2:4])>25:continue
 entry=facts.get(k,[y/1e6,x/1e6,{}])
 if km(entry[0]*1e6,entry[1]*1e6,*r[2:4])>25:continue
 tags={a:b for a,b in fields.get(k,{}).items() if a in ('roof:shape','roof:material') and a not in entry[2]}
 if tags:
  updated[k]=tags;entry[2].update(tags);facts[k]=entry
print(len(updated),sum(map(len,updated.values())),len(facts)-prior)
save(sys.argv[3],updated);save('public/atlas/facts120.json',facts)
