```python
from math import prod
from functools import lru_cache
from sympy import factorint
from collections import Counter

def insert(D,x):
    while x:
        k=x.bit_length()-1
        if k not in D:
            D[k]=x
            return True
        x ^= D[k]
    return False

def perp(D,n):
    for j in range(n):
        if j in D: continue
        w=1<<j
        for k,r in sorted(D.items()):
            if (r&w).bit_count()%2: w |= 1<<k
        yield w

def descend(S):
    L=prod(S[1:])
    E=[-L//i for i in S[1:]]
    primes=sorted({2}|{int(p) for i in range(5) for j in range(i)
                        for p in factorint(E[i]-E[j])})
    G=[-1]+primes
    n=len(G)
    rows={}
    cert=[]
    for p in [0]+primes:
        w=1 if not p else 3 if p==2 else 2
        target=2 if not p else 6 if p==2 else 4
        @lru_cache(None)
        def sc(a):
            assert a
            if not p: return int(a<0)
            k=0
            while a%p==0: a//=p; k^=1
            if p==2: return k|{1:0,3:6,5:4,7:2}[a%8]
            return k|2*int(pow(a%p,(p-1)//2,p)!=1)
        local={}
        witnesses=[]
        def add(vals,tag):
            k=sum(sc(a)<<(i*w) for i,a in enumerate(vals[:4]))
            if insert(local,k): witnesses.append((tag,k))
        for i,e in enumerate(E):
            ds=[e-r for r in E]
            ds[i]=prod(t for t in ds if t)
            add(ds,("T",i))
        def test(a,b):
            ds=[a-r*b for r in E]
            if not all(ds): return
            z=0
            for t in ds: z ^= sc(t)
            if not z: add(ds,("x",a,b))
        if p:
            if p==2:
                for a in range(1,32,2): test(a,4)
            depth=0
            for i in range(5):
                for j in range(i):
                    d=E[i]-E[j]; v=0
                    while d%p==0: d//=p; v+=1
                    depth=max(depth,v)
            for k in range(depth+4):
                if len(local)==target: break
                for e in E:
                    for t in range(1,16 if p==2 else p):
                        if t%p: test(e+p**k*t,1)
                        if len(local)==target: break
                    if len(local)==target: break
        if p and len(local)<target:
            # Degree-two points, in O_K=Z_p[z] with z²=r*z+s.
            # Test f(x) for squareness in K; descend via Norm(x-e_i).
            if p==2:
                ext=[(1,1,False),(0,2,True),(0,-2,True),(2,-2,True),
                     (2,-6,True),(0,10,True),(0,-10,True)]
            else:
                g=next(t for t in range(2,p) if pow(t,(p-1)//2,p)==p-1)
                ext=[(0,g,False),(0,p,True),(0,p*g,True)]
            for r,s,ram in ext:
                if len(local)==target: break
                sq8={((a*a+s*b*b)%8,(2*a*b+r*b*b)%8)
                     for a in range(8) for b in range(8)} if p==2 else set()
                for k in range(depth+3):
                    if len(local)==target: break
                    scale=p**k
                    for e in E:
                        if len(local)==target: break
                        for h in range(8 if p==2 else p):
                            if len(local)==target: break
                            for b0 in (range(1,8) if p==2 else range(1,min(p,6))):
                                a=e+scale*h; b=scale*b0
                                A,B=1,0
                                norms=[]
                                for t in E:
                                    a0=a-t
                                    A,B=A*a0+s*B*b,A*b+B*a0+r*B*b
                                    norms.append(a0*(a0+r*b)-s*b*b)
                                j=0
                                while A%p==0 and B%p==0:
                                    A//=p; B//=p; j^=1
                                if ram:
                                    if not A%p: continue
                                    if j:
                                        c,d=s//p,r//p
                                        A,B=A*c+s*B*d,A*d+B*c+r*B*d
                                elif j:
                                    continue
                                if p==2:
                                    ok=(A%8,B%8) in sq8
                                elif ram:
                                    ok=pow(A%p,(p-1)//2,p)==1
                                else:
                                    ok=pow((A*(A+r*B)-s*B*B)%p,(p-1)//2,p)==1
                                if ok: add(norms,("K",r,s,a,b))
                                if len(local)==target: break
        assert len(local)<=target
        if len(local)==target:
            cols=[sc(a)<<(i*w) for i in range(4) for a in G]
            for z in perp(local,4*w):
                insert(rows,sum(1<<j for j,t in enumerate(cols) if (t&z).bit_count()%2))
        # An incomplete local image is never used to impose constraints.
        cert.append((p,len(local),target,len(rows),witnesses))
    return 4*n-len(rows)-4,4*n,E,cert

bench=[(0,1,22,35,40,51),(0,1,7,35,40,51),(0,1,22,26,35,51),(0,1,26,35,40,51),
       (0,1,7,22,40,51),(0,1,7,22,35,51),(0,1,22,26,40,51),(0,7,22,35,40,51)]
# Compact encoding: interior indices followed by the last index; first is 0.
shortlist="""1 35 40 51 53;2 13 18 27 53;2 13 18 31 53;2 13 18 51 53;1 22 40 51 53;
2 13 27 31 53;2 13 18 38 53;2 13 27 51 53;2 13 18 41 53;1 22 35 51 53;
1 15 40 51 53;2 18 27 31 53;2 18 27 51 53;1 7 35 51 53;2 18 31 51 53;
1 22 26 51 53;2 13 27 41 53;2 13 31 41 53;1 15 26 51 53;2 22 26 51 53;
2 13 18 48 53;2 12 40 51 53;2 15 26 51 53;2 12 35 51 53;1 5 40 51 53;
2 7 22 51 53;1 12 26 51 53;1 15 22 51 52;1 12 22 51 53;1 2 22 51 53;
2 13 18 27 52;1 22 35 40 53;2 27 31 41 53;2 13 18 31 52;2 13 31 46 53;
2 13 18 27 31;2 12 15 51 56;2 13 31 38 53;2 13 31 51 53;2 27 38 41 53;
1 12 15 51 53;2 13 27 31 52;2 13 18 46 52;13 18 27 31 53;2 13 38 48 53;
2 13 18 27 51;2 18 46 48 53;2 22 35 40 53;2 18 31 46 53;2 13 27 46 53;
2 12 22 51 53;1 12 17 30 51;5 16 21 41 54;2 13 18 38 52;2 13 18 31 46;
2 13 18 46 51;2 26 35 40 53;2 13 27 46 52;1 34 39 50 52;2 7 12 51 53;
2 18 31 38 53;2 7 35 40 53;1 5 22 51 52;12 22 35 40 53;2 18 27 31 51;
2 18 31 48 53;5 22 35 40 53;2 27 31 48 53;1 5 22 40 53;2 12 22 40 53;
2 15 22 26 53;2 13 31 38 41;2 18 27 41 46;1 12 37 40 52;12 15 22 35 53;
5 7 22 35 53;2 13 38 48 52;1 12 15 22 53;6 25 34 39 52"""
SS=bench+[(0,*map(int,line.split())) for line in shortlist.split(";")]
anchor=(0,1,2,31,53,55)
r,n,E,C=descend(anchor)
print("anchor:",E,r,n,[(p,d,t,h) for p,d,t,h,_ in C],flush=True)
stats=Counter()
qual=[]
for j,S in enumerate(SS):
    r,n,E,C=descend(S)
    stats[r]+=1
    if j<10: print("leader",S,"rank upper bound",r,flush=True)
    if r<=1:
        qual.append(S)
        print("qualifies:",S,"bound",r,"cols",n,"roots",E,
              "place/dimension/cumulative ranks",[(p,d,h) for p,d,t,h,_ in C],flush=True)
        if len(qual)<=2: print("witnesses:",[(p,z) for p,_,_,_,z in C],flush=True)
print("total",len(SS),"bound distribution",sorted(stats.items()),"qualifying",qual)
```
