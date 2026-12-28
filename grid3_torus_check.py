"""Deterministic full-board checks. Run under Python 3.10+ without -O."""
from collections import Counter,defaultdict
from itertools import product,combinations
from random import Random
if not __debug__: raise RuntimeError('Enable assertions')
stats=Counter()
def check(n,kind,seed):
    rng=Random(seed)
    V=set(product(range(n),repeat=2))
    def move(p,x,y):return ((p[0]+x)%n,(p[1]+y)%n)
    def sphere(p,r):return {move(p,i,j) for i in range(-r,r+1) for j in {r-abs(i),abs(i)-r}}
    R={p:sphere(p,3) for p in V}
    def ring(C):return set().union(*(R[p] for p in C))
    def adj(p):return sphere(p,2)|sphere(p,4)
    frozen=set()
    if kind=='bars':
        assert n%46==0
        D={p for p in V if (p[0]+7*p[1]-seed)%46 in (0,7,14,21)}
    else:
        D=V.copy()
        if kind in ('cycle','path'):
            ys=list(range(0,n,8)) if kind=='cycle' else [0,8]
            frozen={move((0,y),x,0) for y in ys for x in (-1,1)}
            blocked=ring(frozen)
            D=(V-blocked-ring(blocked))|frozen
        if kind=='shared':
            frozen={(1,0),(n-1,0)}
            D=(V-ring(frozen)-set().union(*(adj(p) for p in frozen)))|frozen
        assert D|ring(D)==V
        counts=Counter(z for p in D for z in R[p]|{p})
        order=sorted(D-frozen)
        rng.shuffle(order)
        for p in order:
            cover=R[p]|{p}
            if all(counts[z]>1 for z in cover):
                D.remove(p)
                counts.subtract(cover)
    assert D|ring(D)==V and 23*len(D)>=2*n*n
    G={p:adj(p)&D for p in D}
    idx={}; C=[]
    for p in sorted(D):
        if p in idx:continue
        q=[p];idx[p]=len(C)
        for x in q:
            for y in G[x]:
                if y not in idx:idx[y]=len(C);q.append(y)
        C.append(set(q))
    rings=[ring(c) for c in C]
    r=Counter(z for t in rings for z in t)
    w=[12*len(c)-len(t) for c,t in zip(C,rings)]
    assert sum(w)+sum(i-1 for i in r.values())+len(D&r.keys())==13*len(D)-n*n
    paid=Counter(); got=Counter(); endpoints=Counter(); shares=Counter()
    used=set(); holes=set(); marks=set(); diag=Counter()
    for i,c in enumerate(C):
        H=set().union(*(sphere(p,1) for p in c))-rings[i]
        assert H<=D and not H&holes
        holes.update(H)
        need=3*len(c)-2*w[i]
        if need<=0:continue
        pairs=[(p,t) for p in sorted(H) for a,b in product((-1,1),repeat=2)
               if (t:=move(p,a,b)) in H and p<t]
        axial=len(c)==2 and any(move(p,dx,dy) in c for p in c for dx,dy in [(2,0),(0,2)])
        if not axial:
            p,t=rng.choice(pairs)
            assert idx[p]==idx[t] and not used&{p,t}
            used.update((p,t));diag[idx[p]]+=1
            paid[idx[p]]+=3;got[i]+=3;stats['diagonal']+=1
        else:
            assert need==2
            B=c&r.keys();Z={z for z in rings[i] if r[z]>=2}
            if B:
                endpoints[min(B)]+=2;stats['endpoint']+=1
            elif len(Z)>=2:
                shares.update(rng.sample(sorted(Z),2));stats['shared']+=1
            else:
                p,t=c
                m,=sphere(p,1)&sphere(t,1)
                assert m in H and m not in marks
                marks.add(m);paid[idx[m]]+=2;stats['mark']+=1
            got[i]+=2
    if kind in ('cycle','path'):
        assert {(0,y) for y in ys}<=marks
    E=defaultdict(set)
    for p in marks:
        assert len(G[p])==2
        for q in G[p]:
            assert q not in marks and len(G[q])>=3
            E[p].add(q);E[q].add(p)
    for x,Y in list(E.items()):
        assert len(Y)<=2
        if len(Y)==2:
            p,t=Y
            assert not R[p]&R[t]
    for i,c in enumerate(C):
        a=len(marks&c);e=w[i]-2*(len(c)-1)
        assert e>=4*diag[i] and len(c)>=2*a
        if a:
            u,v=next((p,q) for p in sorted(c) for q in sorted(G[p]-E[p]))
            order=[u,v];seen=set(order)
            for x in order:
                for y in sorted(G[x]-seen):order.append(y);seen.add(y)
            assert seen==c
            seen=set();hits=0
            for x in order:
                k=len(E[x]&seen);hits+=k
                assert k<2 or len(R[x]&ring(seen))>=4
                seen.add(x)
            assert hits==2*a
            assert e>=2 or len(c)>=2*a+2
            assert e or len(c)>=3*a+4
            if all(len(E[x])==2 for x in c if E[x]):stats['closed_components']+=1
        assert paid[i]<=max(0,2*w[i]-3*len(c))
        assert got[i]>=max(0,3*len(c)-2*w[i])
    for z in V:
        assert endpoints[z]<=2*int(z in D and r[z]>0)
        assert shares[z]<=2*max(0,r[z]-1)
        bonus=2*int(z in D and r[z]>0)+(r[z] if r[z]>=2 else 0)
        assert bonus<=2*max(0,r[z]-1)+2*min(int(z in D),r[z])
        assert not (endpoints[z] and shares[z])
        if z in D and r[z]>=2:stats["dual_bonus_sites"]+=1
    assert sum(got.values())==sum(paid.values())+sum(endpoints.values())+sum(shares.values())
    if kind=='bars':assert 23*len(D)==2*n*n
    stats[kind+'_boards']+=1
for n in (32,33,34,35,40,46,48,56):
    for mode in ['random','path','shared']+(['cycle'] if n%8==0 else []):
        for seed in range(6):check(n,mode,seed)
for t in range(46):check(46,'bars',t)
for key in ("diagonal","endpoint","mark","shared","closed_components","dual_bonus_sites"):assert stats[key]>0
print(dict(sorted(stats.items())))
