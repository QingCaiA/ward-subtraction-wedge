"""Read an existing R41 verification transcript. This is independent bookkeeping, not a kernel."""
from pathlib import Path
import re, runpy, json, sys, hashlib
from collections import Counter
BASE=Path(__file__).resolve().parent
LEAN=BASE/'Lean'
AUDIT=BASE/'验收'
def digest(f,lf=False):
    s=f.read_bytes()
    return hashlib.sha256(s.replace(b'\r\n',b'\n') if lf else s).hexdigest()
def report():
    if not __debug__:raise RuntimeError("Use Python without -O")
    env=runpy.run_path(str(LEAN/'verify.py'))
    mods=env['MODS']
    assert env['ENTRY']=='WardHalf' and len(mods)==167 and mods[145]=='WardStrip' and mods[-1]=='WardHalf'
    assert set(mods)=={f.stem for f in LEAN.glob('*.lean')}
    lock=LEAN/'source.lock'
    ls=lock.read_text('utf8').splitlines(True)
    for line in ls:
        h,file=line.rstrip().split('  ')
        assert h==digest(LEAN/file,True),file
    assert ''.join(ls[:146])==(LEAN/'audit/parent.lock').read_text('utf8')
    public=[];private=[];new=[]
    for k,m in enumerate(mods):
        s=(LEAN/(m+'.lean')).read_text('utf8')
        assert not env['BAN'].search(s)
        for priv,n in env['theorem_list'](s):
            (private if priv else public).append((m,n))
            if k>=146:new.append((m,n))
    assert len(new)==148 and len(public)==893 and len(private)==6
    log=AUDIT/'formal.log'
    t=log.read_text('utf8')
    def find(regex):return re.findall(regex,t,re.M)
    times=find('^UTC (.+)$')
    assert len(times)==2 and not find(r'(?i)^(?:FAIL |.*\b(?:error|warning)(?:\([^)]*\))?:)')
    assert t.count('DISTRIBUTION PASS files=15561')==2
    assert 'SOURCE LOCK '+digest(lock,True) in t
    assert 'SOURCE public=893 private=6' in t and 'PUBLIC PASS 893' in t
    assert 'PROOFS PASS 17' in t and 'ROOT PASS WardHalf' in t
    assert 'replaying WardHalf with --fresh' in t
    assert find(r'^> lean -j1 -M3400 -DwarningAsError=true -o (\w+)\.olean ')==mods
    exits=find('^exit=(\\d+) seconds=')
    assert exits==['0']*(len(mods)+5)
    reports=find(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$")
    assert len(reports)==899
    assert set(n for m,n in public)<={n for n,ax in reports}
    sizes=find(r'^MODULE (\S+) (\d+)$')
    slots=find(r'^SLOT (\S+) (\d+) (.+)$')
    ax=find(r'^AX (\S+) (.+) #\[(.*)\]$')
    thm=find(r'^THM (\S+) (.+) #\[(.*)\]$')
    rep=find(r'^REPLAY (.+)$')
    dup=find(r'^RECHECK (\S+) (.+)$')
    assert len(sizes)==len(mods) and set(m for m,_ in sizes)==set(mods)
    assert [(m,int(i))for m,i,n in slots]==[(m,i) for m,tally in sizes for i in range(int(tally))]
    assert [(m,n)for m,i,n in slots]==[(m,n)for m,n,r in ax]
    assert len(set(rep))==len(rep)
    assert Counter(n for _,n,_ in ax)==Counter(rep+[n for _,n in dup])
    assert set(dup)<={(m,n)for m,n,_ in ax}
    assert set(thm)<=set(ax)
    assert set(public)<={(m,n) for m,n,r in thm}
    for m,n in private:
        assert any(k==m and s.startswith('_private.'+m+'.') and s.endswith('.'+n)for k,s,r in thm)
    allowed=env['allowed']
    axioms=set().union(*(allowed(x) for _,_,x in ax))
    assert axioms=={'propext','Classical.choice','Quot.sound'}
    assert all(allowed(x)<=axioms for n,x in reports)
    inv=LEAN/'inventory.tsv'
    rows=''.join(m+'\t'+n+'\t'+','.join(sorted(allowed(a)))+'\n' for m,n,a in sorted(ax))
    assert rows==inv.read_text('utf8')
    baseline=''.join(x for x in rows.splitlines(True)if x.split('\t')[0] in mods[:146])
    assert baseline==(LEAN/'audit/prior.tsv').read_text('utf8')
    assert 'MANIFEST MATCH '+digest(inv,True) in t
    assert f'PASS modules=167 entries={len(slots)} replayed={len(slots)}' in t
    assert f'PASS full project: 167 modules / 893 printed / {len(ax)} physical / {len(rep)} unique / {len(dup)} separately replayed copies' in t
    exp=json.loads((AUDIT/'experiment.json').read_text('utf8'))
    assert exp['boundaryGrid']['games']==3850 and sum(s['area']for s in exp['baseline'].values())==10109
    assert exp['controls']['samples'][0]['p']==722 and not exp['controls']['cyclic']['validStart']
    mem=find('^min free MiB=(\\d+) peak sampled private MiB=(\\d+)$')
    return dict(root='WardHalf',lean='4.36.0',commit=env['PIN'],UTC=times,
        distributionFiles=15561,modules=len(sizes),inherited=146,newModules=21,newTheorems=len(new),
        public=len(public),private=len(private),commands=len(exits),physical=len(ax),unique=len(rep),
        separatelyReplayed=len(dup),theoremEntries=len(thm),newPhysical=len(ax)-len(baseline.splitlines()),
        axioms=sorted(axioms),fullProofPrints=17,officialFresh=True,freeMinMiB=min(int(x)for x,y in mem),
        childPeakSampleMiB=max(int(y) for x,y in mem),formalSHA256=digest(log),sourceLF=digest(lock,True),
        inventoryLF=digest(inv,True),casesSHA256=digest(AUDIT/'experiment.json')),new
if __name__=='__main__':
    record,names=report()
    table='module\tdeclaration\n'+''.join(m+'\t'+n+'\n'for m,n in names)
    if '--record' in sys.argv:
        (AUDIT/'new.tsv').write_text(table,'utf8',newline='\n')
        (AUDIT/'receipt.json').write_text(json.dumps(record,indent=2)+'\n','utf8',newline='\n')
    assert (AUDIT/'new.tsv').read_text('utf8')==table
    assert json.loads((AUDIT/'receipt.json').read_text('utf8'))==record
    print(json.dumps(record,indent=2))

