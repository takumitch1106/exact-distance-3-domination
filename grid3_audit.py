"""Run with Python 3.10+ without -O. No third-party packages required."""
from itertools import product, combinations
from functools import lru_cache
from pathlib import Path
import hashlib
if not __debug__:
    raise RuntimeError("Assertions must be enabled")
for name,expected in [('Grid3Lower.lean','2863d4c0cfd834ab35ac02e146403bc984badc4cb5292eb2e030ac1a1534c65b'),('Grid3Density.lean','5625dbfd4e3434803fa25d76c136c3e47833faee5121a2d9390b27a6e87bed2c')]:
    p=Path(__file__).with_name(name)
    if p.exists():
        assert hashlib.sha256(p.read_bytes()).hexdigest()==expected
        print(name,'matches')
    else:
        print(name,'missing, digest check skipped')
O=(0,0)
def d(x,y=O):return sum(abs(a-b) for a,b in zip(x,y))
def ring(x,r=3):
    return {(x[0]+i,x[1]+j) for i,j in product(range(-r,r+1),repeat=2) if abs(i)+abs(j)==r}
L=ring(O,2)|ring(O,4)
for v in L:
    a=ring(O)&ring(v)
    assert len(a)>=2 and all(2*sum(p[i] for p in a)==len(a)*v[i] for i in (0,1))
def deficient(c):
    R=set.union(*map(ring,c))
    if 2*(12*len(c)-len(R))>=3*len(c):return False
    H=set.union(*(ring(x,1) for x in c))-R
    if len(c)==2 and d(*c)==2 and len(R)==22:
        assert any(d(p,c[0])==d(p,c[1])==1 for p in H)
    else:
        assert any(abs(x-u)==abs(y-v)==1 for (x,y),(u,v) in combinations(H,2))
    return True
for k in range(3):
    print('rooted configurations, deficient',k+1,sum(deficient((O,)+s) for s in combinations(L,k)))
A={(-1,0),(1,0)}
assert {p for p in L if not ring(p)&A}=={(0,4),(0,-4)}
assert ring((-1,4))&ring((1,4))=={(0,2),(0,6)}
assert len(ring((1,0))&ring((4,3)))==4
assert len(ring((0,5))&ring((1,0)))>=2
T=[[27,25,21,18],[23,21,13,10],[19,15,7,4],[15,11,3,0]]
for a,b,l,h in product((-1,1),(-1,1),range(4),range(4)):
    assert 46-len({(a*i+7*b*j-k)%46 for i,j in ring(O)|{O} if i>=-l and j>=-h for k in (0,7,14,21)})==T[l][h]
print('64 boundary cases passed')
def solve(n):
    pts=list(product(range(n),repeat=2))
    # Build shortest paths by BFS on edges only.
    adj={p:ring(p,1)&set(pts) for p in pts}
    masks=[]
    for p in pts:
        seen=front={p}
        for _ in range(3):
            front=set().union(*(adj[v] for v in front))-seen
            seen=seen|front
        assert front==ring(p)&set(pts)
        masks.append(sum(1<<pts.index(x) for x in front|{p}))
    cols=sorted([[m for m in masks if m>>i&1] for i in range(n*n)],key=len)
    bits=sorted(range(n*n),key=lambda i:masks[i].bit_count())
    @lru_cache(None)
    def dp(u):
        if not u:return 0
        j=next(j for j,i in enumerate(bits) if u>>i&1)
        return 1+min(dp(u&~m) for m in cols[j])
    best=dp((1<<(n*n))-1)
    assert 2*n*n<=23*best<=2*n*n+368*n
    if n>=6:assert 46*best<=4*n*n+122*n-48
    return best
for n in range(1,8):print(n,solve(n),flush=True)
