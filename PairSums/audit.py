"""Offline cross-check of the frozen log, declaration inventory and theorem index."""
from pathlib import Path
from collections import Counter,defaultdict
import sys,re,json,hashlib
sys.dont_write_bytecode=True
root=Path(__file__).resolve().parent
src=root/'Lean'
sys.path.insert(0,str(src))
import verify as v
out=root/'验收'
log=(out/'formal.log').read_text(encoding='utf8')
write='--record' in sys.argv
def need(cond,why):
    if not cond: raise ValueError(why)
def compare(path,txt):
    if write:
        with path.open('x',encoding='utf8',newline='\n') as f:f.write(txt)
    else:
        need(path.read_text(encoding='utf8')==txt,path)
def digest(p):
    return hashlib.sha256(p.read_bytes().replace(b'\r\n',b'\n')).hexdigest()
def matches(pattern):
    return re.findall('^'+pattern+'$',log,re.M)
for p in [m+'.lean' for m in v.MODS]+['audit/Replay.lean','audit/Proofs.lean','lean-toolchain','verify.py']:
    need(log.count(digest(src/p)+'  '+p+'\n')==1,p)
need(log.count('ROOT PASS FiveCheck\n')==1 and v.ENTRY=='FiveCheck','root replay')
need('PASS full project:' in log and 'FAIL ' not in log and 'replaying FiveCheck with --fresh' in log,'complete log')
need(log.count('> leanchecker --fresh --verbose FiveCheck\n')==1,'official entry')
need(matches(r'> lean -j1 -M3400 -DwarningAsError=true -o (\w+)\.olean \1\.lean')==v.MODS,'build list')
need('SOURCE LOCK '+digest(src/'source.lock') in log,'source lock')
need(len(matches(r'DISTRIBUTION PASS files=15561 manifest='+digest(src/'audit/distribution.sha256')))==2,'distribution checks')
need(log.count('PROOFS PASS '+str(len(v.PROOFS))+'\n')==1,'proof printing')
proofs=log.split('> lean -j1 -M3400 -DwarningAsError=true Proofs.lean\n',1)[1].split('\nexit=0',1)[0]
need(re.findall(r'^theorem (\S+)',proofs,re.M)==v.PROOFS and '⋯' not in proofs and 'sorry'not in proofs,'proofs')
need("Wedge.Single.Survives" in proofs and "Wedge.Five.Answer" in proofs,"definition printing")
need(len(matches(r'exit=0 seconds=.+'))==len(v.MODS)+5,'commands')
for l in (src/'source.lock').read_text('utf8').splitlines():
    t,k=l.split('  ',1)
    need(digest(src/k)==t,'pin '+k)
rows=matches(r'AX (\S+) (.+) #\[([^\]]*)\]')
thms=matches(r'THM (\S+) (.+) #\[([^\]]*)\]')
replays=matches(r'REPLAY (.+)')
extra=matches(r'RECHECK (\S+) (.+)')
slots=matches(r'SLOT (\S+) (\d+) (.+)')
need(len(slots)==len(rows) and [(m,n)for m,i,n in slots]==[(m,n)for m,n,a in rows],'slot labels')
need(len({(m,n)for m,i,n in slots})==len(rows),'slot duplicates')
for m in v.MODS:
    seq=[int(i)for k,i,n in slots if k==m]
    need(seq==list(range(len(seq))),'slot order '+m)
need('PHYSICAL SLOTS PASS '+str(len(rows)) in log,'slot checks')
compare(out/'物理槽.tsv','module\tindex\tname\taxioms\n'+''.join(f'{m}\t{i}\t{n}\t{a}\n'for (m,i,n),(_,_,a) in zip(slots,rows,strict=True)))
byname=defaultdict(list)
for m,n,ax in rows:
    need(v.allowed(ax)<=v.ALLOW,'unapproved axiom')
    byname[n].append(m)
need(len(set(replays))==len(replays)==len(byname) and set(replays)==set(byname),'replay')
expected=Counter((m,n) for n,ms in byname.items() for m in ms[1:])
need(expected==Counter(extra),'physical duplicates')
need(Counter(thms)<=Counter(rows),'theorems')
need(dict(matches(r'MODULE (\S+) (\d+)'))=={m:str(sum(k==m for k,_,_ in rows))for m in v.MODS},'counts')
inventory=''.join(m+'\t'+n+'\t'+','.join(sorted(v.allowed(a)))+'\n' for m,n,a in sorted(rows))
need((src/'inventory.tsv').read_text(encoding='utf8')==inventory,'manifest')
need('MANIFEST MATCH '+digest(src/'inventory.tsv') in log,'manifest hash')
prints=matches(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)")
checked={(m,n):v.allowed(a)for m,n,a in thms}
idx=['scope\tmodule\tline\tvisibility\tname\tkernel_name\taxioms']
names=[]
for i,m in enumerate(v.MODS):
    s=(src/(m+'.lean')).read_text(encoding='utf8')
    lines=[(j,t) for j,t in enumerate(s.splitlines(),1) if re.match(r'^(private )?theorem (\S+)',t)]
    for (priv,n),(ln,decl) in zip(v.theorem_list(s),lines,strict=True):
        raw=re.match(r'^(private )?theorem (\S+)',decl)
        need(n.endswith('.'+raw[2]) and priv==bool(raw[1]),'line mismatch '+n)
        ids=[y for k,y in checked if k==m and ((priv and y.startswith('_private.'+m+'.') and y.endswith('.'+n)) or (not priv and y==n))]
        need(len(ids)==1,n)
        nm=ids[0]
        ax=checked[m,nm]
        need([v.allowed(a)for y,a in prints if y==nm]==[ax]*(1+int(nm in v.PROOFS)),nm)
        idx.append('\t'.join(['new' if i>=119 else 'S1' if i>=91 else 'A2' if i>=76 else 'reused',m,str(ln),'private' if priv else 'public',n,nm,','.join(sorted(ax))]))
        names.append(nm)
need(len(v.MODS)==133 and v.MODS[118]=='SingleMain' and v.MODS[90]=='R41Main' and v.MODS[75]=='Intersect' and v.MODS[-1]=='FiveCheck','module split')
need(sum(row.startswith('reused\t') for row in idx)==387,'baseline names')
need(sum(row.startswith('A2\t') for row in idx)==87,'A2 names')
need('Wedge.Lift.mainResult' in names and 'Wedge.Lift.periodByWindow' in names,'entry points')
need(sum(row.startswith('S1\t')for row in idx)==123,'S1 count')
need(sum(row.startswith('new\t')for row in idx)==70,'new count')
need(all(x in names for x in v.PROOFS),'all core proofs')
olditems=(src/'audit/prior.tsv').read_text('utf8')
need(''.join(line for line in inventory.splitlines(True) if line.split('\t')[0] in v.MODS[:119])==olditems,'S1 modules')
need('S1 MANIFEST MATCH '+hashlib.sha256(olditems.encode()).hexdigest() in log,'predecessor')
need(''.join(digest(src/(m+'.lean'))+'  '+m+'.lean\n' for m in v.MODS[:119])==(src/'audit/parent.lock').read_text('utf8'),'parent checksums')
need(Counter(names+v.PROOFS)==Counter(k for k,_ in prints),'named proofs')
compare(out/'具名定理索引.tsv','\n'.join(idx)+'\n')
compare(out/'同名副本.tsv','name\tfirst_module\textra_module\n'+''.join(n+'\t'+byname[n][0]+'\t'+m+'\n'for m,n in sorted(extra)))
mem=matches(r'min free MiB=(\d+) peak sampled private MiB=(\d+)')
summary=dict(entry=v.ENTRY,baseline_modules=119,baseline_named=597,lean_commit=v.PIN,UTC=matches(r'UTC (.+)'),modules=len(v.MODS),
    new_modules=v.MODS[119:],new_theorems=sum(x.startswith('new\t') for x in idx),
    public=sum(not n.startswith('_private.') for n in names),private=sum(n.startswith('_private.')for n in names),
    physical=len(rows),unique=len(replays),duplicates=len(extra),theorems_including_generated=len(thms),
    allowed=sorted({x for _,_,a in rows for x in v.allowed(a)}),
    inventory=digest(src/'inventory.tsv'),log_lf=digest(out/'formal.log'),
    sampled_min_free_MiB=min(int(x)for x,_ in mem),sampled_peak_private_MiB=max(int(y)for _,y in mem),proofs=v.PROOFS,official=['FiveCheck'],lock=digest(src/'source.lock'),status='PASS')
need(summary["allowed"]==['Classical.choice','Quot.sound','propext'],'whitelist')
need(len(summary['UTC'])==2,'incomplete time markers')
s=json.dumps(summary,indent=2,ensure_ascii=False)+'\n'
compare(out/'receipt.json',s)
print(s)

