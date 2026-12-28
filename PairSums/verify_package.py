"""Verify the unpacked evidence, without network access."""
from pathlib import Path
from hashlib import sha256
import json,re,runpy
R=Path(__file__).resolve().parent
def guard(test,msg):
    if not test:raise ValueError(msg)
def hashfile(f):return sha256(f.read_bytes()).hexdigest()
def check():
    items={}
    for line in (R/'SHA256SUMS.txt').read_text('utf8').splitlines():
        t,k=line.split('  ',1);p=(R/k).resolve()
        guard(p.is_relative_to(R) and p not in items and p.is_file(),k)
        guard(hashfile(p)==t,'bad hash '+k)
        items[p]=t
    print('hashes',len(items),'OK')
    l=json.loads((R/'验收/receipt.json').read_text('utf8'))
    guard(l['status']=='PASS' and l['entry']=='FiveCheck' and l['new_theorems']==70,'formal receipt')
    runpy.run_path(str(R/'audit.py'),run_name='__main__')
    runpy.run_path(str(R/'rechecks.py'),run_name='__main__')
if __name__=='__main__':check()
