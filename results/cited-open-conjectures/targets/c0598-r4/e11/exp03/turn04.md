```python
from itertools import combinations_with_replacement, permutations
from functools import cache
from math import gcd
from collections import Counter
import time

def scan(q):
    F = (1 << q) - 1
    R = [tuple(((v << s) | (v >> (q-s))) & F for s in range(q)) for v in range(F+1)]
    neck = [min(row) for row in R]
    to_min = [tuple(i for i,v in enumerate(row) if v == min(row)) for row in R]
    units = [u for u in range(1,q) if gcd(u,q)==1]
    U = [[sum(1 << (i*u % q) for i in range(q) if b>>i & 1)
          for b in range(F+1)] for u in units]
    neg = U[-1]
    def gauge(a,b,c):
        return neck[a],neck[b],min(R[c][(-i-j)%q] for i in to_min[a] for j in to_min[b])
    def orbit(key):
        out = set()
        for u in U:
            x,y,z = (u[h] for h in key)
            for a,b,c in ((x,y,z),(neg[z],neg[y],neg[x])):
                out.update((gauge(a,b,c),gauge(b,c,a),gauge(c,a,b)))
        return out
    @cache
    def opts(a,b):
        off = 1 | (1 << b) | (1 << ((b-a)%q))
        return [v for v in range(F+1) if v >> (-a%q) & 1 and not v & off]
    @cache
    def covkey(a,b,c):
        if a.bit_count()+b.bit_count()+c.bit_count()<q:
            return False
        return any(a|y|z == F for y in set(R[b]) for z in set(R[c]))
    def cov(a,b,c):
        return covkey(*sorted((neck[a],neck[b],neck[c])))
    def N3(T):
        x,y,z=T
        H=((F,x,neg[z]),(neg[x],F,y),(z,neg[y],F))
        N=[sum(R[H[i][j]][v] << (j*q) for j in range(3)) for i in range(3) for v in range(q)]
        return H,N
    def path(N):
        def grow(v,S,left):
            opts = (N[v] ^ (1<<v)) & S
            if left==1:
                return bool(opts)
            tail = S & ~N[v]
            while opts:
                bit = opts & -opts
                opts ^= bit
                if grow(bit.bit_length()-1,tail,left-1):
                    return True
            return False
        return any(grow(v,(1<<len(N))-1,5) for v in range(0,len(N),q))
    seen, seen_gaps, bases = set(),set(),[]
    for gaps in combinations_with_replacement(range(1,q),3):
        if gaps in seen_gaps:
            continue
        seen_gaps.update(tuple(sorted(g*u%q for g in gaps)) for u in units)
        a,b,c=gaps
        X,Y,Z=opts(a,b),opts(b,c),opts(c,a)
        def pair(x,y,a,c):
            return (x | R[x][a] | neg[y] | R[neg[y]][c])==F and not cov(x,neg[y],0)
        XY={x:[y for y in Y if pair(x,y,a,c)] for x in X}
        YZ={y:{z for z in Z if pair(y,z,b,a)} for y in Y}
        ZX={x:{z for z in Z if pair(z,x,c,b)} for x in X}
        for x in X:
            for y in XY[x]:
                for z in YZ[y] & ZX[x]:
                    k=gauge(x,y,z)
                    if k in seen:
                        continue
                    o=orbit(k)
                    seen.update(o)
                    rep=min(o)
                    if not path(N3(rep)[1]):
                        bases.append(rep)
    bases.sort()
    assert len(bases)=={8:63,9:150}[q]
    print(q,"complete triangle bases",len(bases),flush=True)

    @cache
    def stabsel(a,b):
        stab=[s for s in range(q) if R[a][s]==a and R[b][s]==b]
        return frozenset(h for h in range(F+1) if all(R[h][s]>=h for s in stab))
    counts=Counter()
    game=[]
    for ix,T in enumerate(bases):
        x,y,z=T
        H,N=N3(T)
        rings=set()
        for a in range(1,q):
            for b0 in range(q):
                h=1<<b0
                if h&x or not h&R[x][a]:
                    continue
                for b1 in range(q):
                    if h==1<<b1 or (1<<b1)&(x|R[x][a]):
                        continue
                    C0 = R[y][b1] & ~R[y][b0] & ~(neg[z] | R[neg[z]][a])
                    C1 = neg[z] & ~R[neg[z]][a] & ~(R[y][b0] | R[y][b1])
                    for c0 in range(q):
                        if C0>>c0&1:
                            for c1 in range(q):
                                if C1>>c1&1:
                                    t=(1 | 1<<a,h | 1<<b1,1<<c0 | 1<<c1)
                                    rings.update(zip(*(R[v] for v in t)))
        assert rings
        rings=sorted(rings)
        avoid=[]
        for i in range(3):
            single=[sum(1<<j for j,t in enumerate(rings) if not t[i]>>v&1) for v in range(q)]
            vals=[(1<<len(rings))-1]
            for m in range(1,F+1):
                bit=m & -m
                vals.append(vals[m^bit] & single[bit.bit_length()-1])
            avoid.append(vals)

        auto=[]
        for p in permutations(range(3)):
            for u in U:
                for s in range(q):
                    if R[u[x]][s]!=H[p[0]][p[1]]:
                        continue
                    for t in range(q):
                        if R[u[y]][(t-s)%q]==H[p[1]][p[2]] and R[u[z]][(-t)%q]==H[p[2]][p[0]]:
                            auto.append((p,u,(0,s,t)))
        def images(e):
            for p,u,shift in auto:
                h=[0]*3
                for i in range(3):
                    h[p[i]]=R[u[e[i]]][shift[i]]
                yield min(zip(*(R[v] for v in h)))
        E=[]
        for i in range(3):
            j,k=[d for d in range(3) if d!=i]
            E.append([h for h in range(F+1) if not cov(H[j][i],H[k][i],h)])
        @cache
        def cs(a,b):
            return [c for c in E[2] if not cov(a,b,c)]
        used=set()
        for a in E[0]:
            if a!=neck[a]:
                continue
            for b in E[1]:
                if b not in stabsel(a,0):
                    continue
                ab=avoid[0][a]&avoid[1][b]
                allowed=stabsel(a,b)
                for c in cs(a,neck[b]):
                    if c not in allowed or not (a|b|c):
                        continue
                    e=(a,b,c)
                    if e in used:
                        continue
                    used.update(images(e))
                    counts["connected no rainbow"]+=1
                    if not ab&avoid[2][c]:
                        continue
                    counts["also missed cycle"]+=1
                    NN=[h | R[neg[e[v//q]]][v%q] << (3*q) for v,h in enumerate(N)]
                    NN.extend((F << (3*q)) | sum(R[e[i]][v] << (i*q) for i in range(3))
                              for v in range(q))
                    if path(NN):
                        continue
                    counts["also P6-free"]+=1
                    full=(1<<(4*q))-1
                    if not any(NN[i*q]|NN[j]|NN[k]==full for i in range(4)
                               for j in range(4*q) for k in range(j,4*q)):
                        counts["game needed"]+=1
                        game.append((T,e))
        cs.cache_clear()
        if (ix+1)%25==0 or ix+1==len(bases):
            print(q,ix+1,"/",len(bases),dict(counts),"game inputs",game[:8],flush=True)

for q in (8,9):
    scan(q)
```
