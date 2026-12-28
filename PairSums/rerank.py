"""Independent counts from regression.csv, optionally compare S1 contacts.csv."""
from pathlib import Path
import csv,sys,math,collections,json
if not __debug__:raise RuntimeError('Use a normal Python interpreter')
base=Path(__file__).resolve().parent
previous=None
if len(sys.argv)==2:
    previous={(r['a'],r['b'],r['c']):r for r in csv.DictReader(Path(sys.argv[1]).open(encoding='utf-8-sig'))}
    assert len(previous)==9389
fields={'gcd':'g','hit':'hit','p':'S','qO':'qO','qG':'qG','L':'L','plus':'plus_count','minus':'minus_count'}
counts=collections.Counter()
totals=collections.Counter()
bybranch=collections.defaultdict(collections.Counter)
for r in csv.DictReader((base/'regression.csv').open(encoding='utf8')):
    a,b,c=[int(r[k])for k in 'abc']
    tag=r['hit']
    p,g,D=[int(r[k])for k in ('p','gcd','width')]
    if previous is not None:
        f=previous.pop(tuple(str(k)for k in (a,b,c)))
        assert all(f[y]==r[x]for x,y in fields.items())
    assert D==c-b-2*min(b-2*a,a%(c-b)) and g==math.gcd(a,b,c)
    others={a+b,a+c,b+c}-{p}
    out=[[],[],[]]
    for d in range(g,p,g):
        if p%d or any(m%d==0 for m in (a,b,c,a+b+c,*others)):continue
        m=p//d
        out[0].append(m)
        residues={i%d for i in others}
        if len(residues)!=2 or min(min(z,d-z)for z in residues)<g*m or a<g*m:continue
        out[1].append(m)
        if p!=b+c and D<g*m:continue
        out[2].append(m)
    assert list(map(len,out))==[int(r[k]) for k in ('oldCount','marginCount','finalCount')]
    assert sorted(out[-1])==[int(k)for k in r['remainingM'].split()]
    row=dict(single=1,base=not out[0],margin=not out[1],arith=not out[2],
             triple=bool(int(r['triples'])),combined=bool(not out[2] or int(r['triples'])))
    bybranch[tag].update(row);counts.update(row)
    totals.update({k:len(o) for k,o in zip(['base','margin','arith'],out)})
assert not previous and counts['single']==9389
print(json.dumps(dict(previous=bool(len(sys.argv)==2),fields=fields,bybranch=bybranch,counts=counts,candidates=totals),
                 sort_keys=True,indent=2))
