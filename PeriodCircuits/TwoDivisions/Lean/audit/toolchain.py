"""Bytewise lock of distribution executables, shared objects and Lean module data."""
from pathlib import Path
import hashlib,sys
def dig(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
def check(bindir,lock,write=False):
    base=Path(bindir).resolve().parent
    paths=[p for p in (base/'bin').iterdir() if p.is_file()]
    paths.extend(p for p in (base/'lib'/'lean').rglob('*') if p.is_file() and ('.olean' in p.name or p.suffix in {'.ir','.sig','.dll','.so','.dylib','.ilean'}))
    body=''.join(dig(p)+'  '+p.relative_to(base).as_posix()+'\n'for p in sorted(paths))
    if write:
        with lock.open('x',encoding='utf8',newline='\n')as f:f.write(body)
    if lock.read_text('utf8')!=body:raise ValueError('distribution mismatch')
    return f'DISTRIBUTION PASS files={len(paths)} manifest={hashlib.sha256(body.encode()).hexdigest()}'
if __name__=='__main__':
    print(check(sys.argv[1],Path(__file__).with_name('distribution.sha256'),'--record'in sys.argv))

