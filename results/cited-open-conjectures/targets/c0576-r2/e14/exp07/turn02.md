```python
from itertools import combinations, product, permutations
from pathlib import Path
from math import comb

# Execute our helper by path: the sandbox script directory need not be the cwd.
p = Path("vamos_parity_exp.py")
if p.is_file():
    exec(compile(p.read_text(), str(p), "exec"))
else:
    E=255
    legs=[3,12,48,192]
    pts=[1<<i for i in range(8)]
    lines=[i|j for i,j in combinations(pts,2)]
    def sub(i,j): return i&j==i
    quads=[legs[i]|legs[j] for i,j in combinations(range(4),2) if (i,j)!=(2,3)]
    planes=sorted(quads+[sum(t) for t in combinations(pts,3) if not any(sub(sum(t),h) for h in quads)])
    flats=[0]+pts+lines+planes+[E]
    LH={l:[h for h in planes if sub(l,h)] for l in lines}
    HL={h:[l for l in lines if sub(l,h)] for h in planes}
    def c2(x): return x*(x-1)//2
    def c3(x): return x*(x-1)*(x-2)//6
    def trade(S):
        return {sum(1<<(2*i+j) for i,j in zip(S,t)):1-2*(sum(t)%2) for t in product(range(2),repeat=3)}
    def score(a,c,bh):
        V=a**3-sum(x**3 for x in bh.values())
        Q=c3(a-1)-sum(c3(x) for x in bh.values())
        for l,x in c.items():
            B=sum(bh[h] for h in LH[l]); k=len(LH[l])
            V-=3*(a-B)*x*x+2*(k-1)*x**3
            Q+=(1-a+B)*c2(x)-2*(k-1)*c3(x+1)
        return V,Q
    def orbits(S):
        G=[[1<<(2*pi[i]+(j^t[i])) for i in range(4) for j in range(2)]
           for pi in permutations(range(4)) if set(pi[2:])=={2,3} and {pi[i] for i in S}==set(S)
           for t in product(range(2),repeat=4) if sum(t[i] for i in S)%2==0]
        def orb(F):
            pool=set(F); O=[]
            while pool:
                f=min(pool)
                o=sorted({sum(g[i] for i in range(8) if f>>i&1) for g in G})
                O.append(o);pool.difference_update(o)
            return O
        return orb(lines),orb(planes)
print("lattice",len(lines),len(planes),"cwd helper",p.is_file())
for S in [(0,1,2),(0,2,3)]:
    t=trade(S); lo,ho=orbits(S)
    assert all(sum(t.get(h,0) for h in LH[l])==0 for l in lines)
    print("legs",S)
    print("line orbits",[(o[0],len(o)) for o in lo])
    print("plane orbits",[(o[0],len(o),t.get(o[0],0)) for o in ho])
    count=0; packing=[]
    for a in range(6,13):
        allowed=[]
        for b in range(2,a-3):
            c={l:(l*31+a)%4 for l in lines}
            m={h:b if h in t else (13*h+b)%(a-2) for h in planes}
            v,q=score(a,c,m)
            vf,qf=score(a,c,{h:m[h]+t.get(h,0) for h in planes})
            assert (vf-v,qf-q)==(-24*b,-4*(b-1))
            count+=1
            if 2*(b+1)<=a: allowed.append(b)
        packing.append((a,allowed))
    print("shift checks",count,"point-packing survivors",packing)
```
