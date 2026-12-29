"""Produce bit certificates for the Lean checker from literal ordinary mex, including all smaller shifts."""
from pathlib import Path
from math import gcd
import sys
def play(m):
 a,b,c=m;G=[];seen={}
 for n in range(2000000):
  if n>=c:
   word=bytes(G[-c:])
   if word in seen:break
   seen[word]=n
  options={G[n-i] for i in m if n>=i}
  G.append(next(i for i in range(4) if i not in options))
 else:raise RuntimeError(m)
 p=n-seen[word];Q=seen[word]-c;q=Q
 while q>0 and (G[q-1]==0)==(G[q-1+p]==0):q-=1
 while len(G)<Q+p+2*c+2:G.append(G[-p])
 G=G[:Q+p+2*c+2]
 O=lambda i:G[q+(i-q)%p]==0
 assert all(any(O(i)!=O(i+d) for i in range(p)) for d in range(1,p))
 return p,q,Q,O,G
def turnData(m,p,O):
 a,b,c=m
 (u,v,w),=[(u,v,w) for u,v,w in [(a,b,c),(a,c,b),(b,c,a)] if (u+v)%p==0]
 R={i for i in range(p) if O(i) and not O(i+u+w)}
 T={i for i in range(p) if O(i+u) and not O(i+w)}
 K,rem=divmod(len(R)*(v+w)+len(T)*(u+w),p)
 assert rem==0
 return u,v,w,R,T,K
def emit(m):
 a,b,c=m;p,q,Q,O,G=play(m);u,v,w,R,T,K=turnData(m,p,O)
 r,t=len(R),len(T);D=gcd(r,t,K)
 masks=[hex(sum((x==j)<<i for i,x in enumerate(G))) for j in range(3)]
 name=f'sample{a}'
 print(m,p,q,Q,r,t,K,D)
 return f'''
def {name} : Seed :=
  ⟨{a},{b},{c},{p},{q},{Q},
    {masks[0]},
    {masks[1]},
    {masks[2]}⟩

theorem checked{a} :
    region {a} {b} {c} ∧ Exact {a} {b} {c} {p} {q} {Q} ∧
    Only (loss {a} {b} {c}) {p} {q} {u} {v} {w} ∧
    Census (loss {a} {b} {c}) {p} {q} {u} {v} {w} {p} {r} {t} ∧
    Turns {u} {v} {w} {p} {r} {t} {K} ∧
    Size (loss {a} {b} {c}) {q} {u} {v} {w} {p} {D} ∧
    (∀ k, Size (loss {a} {b} {c}) {q} {u} {v} {w} {p} k → k≤{D}) := by
  have h : region {a} {b} {c} := by unfold region;decide
  have v : {name}.valid=true := by decide +kernel
  have e := seedExact {name} h v (by decide +kernel)
  have g : Exact {a} {b} {c} {p} {q} {Q} := e
  have s := getOnly h g (u:={u}) (v:={v}) (w:={w}) (by unfold Stretch.Arrangement;decide)
    (by decide) (by decide) (by decide)
  have x : M (loss {a} {b} {c}) {p} {q} ({u}+{w}) {v}={r} :=
    (readM {name} ({name}.certify v) ({u}+{w}) {v} (by decide +kernel) (by decide)).trans (by decide +kernel)
  have y : M (loss {a} {b} {c}) {p} {q} ({v}+{w}) {u}={t} :=
    (readM {name} ({name}.certify v) ({v}+{w}) {u} (by decide +kernel) (by decide)).trans (by decide +kernel)
  have z : Census (loss {a} {b} {c}) {p} {q} {u} {v} {w} {p} {r} {t} :=
    ⟨1,by decide,by decide,by rw [x,Nat.one_mul],by rw [y,Nat.one_mul]⟩
  have b : Turns {u} {v} {w} {p} {r} {t} {K} := by unfold Turns;decide
  have f := decomposition s z b
  have ct : count {r} {t} {K}={D} := by decide +kernel
  dsimp only at f
  rw [ct] at f
  exact ⟨h,g,s,z,b,f.1,f.2.1⟩
'''
def main():
 s='''import FiniteCheck
namespace Wedge.Circuit
open Stretch Single Ledger
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000
'''
 for m in [(53,110,127),(65,133,143),(75,153,169),(64,136,163)]:
  s+=emit(m)
 s+='''
/-- A true H-only example in which no red phase lies in the first W positions. -/
theorem noAnchor :
    Exact 64 136 163 227 3474 3538 ∧
    (∀ i, i<27 → ¬ Red (loss 64 136 163) 64 136 (3632+i)) := by
  refine ⟨checked64.2.1,?_⟩
  have h : sample64.valid=true := by decide +kernel
  have b := sample64.certify h
  have x : ∀ i, i<27 → sample64.val (3632+i)=0 → sample64.val (3632+i+200)=0 := by
    intro i l
    have a : ∀ k : Fin 27, sample64.val (3632+k.val)=0 → sample64.val (3632+k.val+200)=0 := by decide +kernel
    exact a ⟨i,l⟩
  intro i l y
  have g : 3632+i+200<sample64.stop := Nat.lt_of_lt_of_le (by omega : 3632+i+200<3859) (by decide +kernel)
  apply y.2
  have g1 := x i l
  rw [b.code _ g,b.code _ (by omega)] at g1
  exact g1 y.1
end Wedge.Circuit
'''
 q=play((64,136,163))[2]
 s=s.replace('3474 3538','3474 '+str(q))
 f=Path(__file__).with_name('Lean')/'SampleEvidence.lean'
 if '--save' in sys.argv:f.write_text(s,encoding='utf8',newline='\n')
 else:assert f.read_text('utf8')==s
if __name__=='__main__':main()
