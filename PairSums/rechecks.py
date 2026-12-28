"""Compare both complete fresh runs, ignoring only time, memory measurements and replay traversal order."""
from pathlib import Path
from collections import Counter
import sys,re,hashlib
R=Path(__file__).resolve().parent
def read(f):
    s=Path(f).read_text(encoding='utf8')
    if s.count('PASS full project: 133 modules / 661 printed / 4382 physical / 4356 unique / 26 separately replayed copies')!=1:
        raise ValueError('incomplete run')
    if 'FAIL ' in s or 'warning:' in s or 'error:' in s:raise ValueError('bad run')
    if s.count('exit=0 seconds=')!=138:raise ValueError('command count')
    if s.count('DISTRIBUTION PASS files=15561')!=2 or s.count('replaying FiveCheck with --fresh')!=1:raise ValueError('tools')
    if s.count('PASS modules=133 entries=4382 replayed=4382')!=1:raise ValueError('replay')
    ordered=[];free=[]
    for line in s.splitlines():
        if line.startswith(('UTC ','min free MiB=','WAIT free MiB=','RETRY attempt=','exit=0 seconds=')):continue
        if line.startswith(('REPLAY ','RECHECK ')):free.append(line)
        else:ordered.append(line)
    return ordered,sorted(free)
def main():
    a,b=read(R/'验收/formal.log')
    c,d=read(sys.argv[1] if len(sys.argv)>1 else R/'验收/reproduction.log')
    if b!=d or len(b)!=4382:raise ValueError('name/multiplicity mismatch')
    if a!=c:
        for i,(x,y) in enumerate(zip(a,c)):
            if x!=y:raise ValueError((i,x[:80],y[:80]))
        raise ValueError('ledger length')
    print('PASS 2x 133 modules; 2x 4382 physical replays; 2x fresh. Normalized transcript SHA256',
          hashlib.sha256('\n'.join(a+b).encode('utf8')).hexdigest())
if __name__=='__main__':main()
