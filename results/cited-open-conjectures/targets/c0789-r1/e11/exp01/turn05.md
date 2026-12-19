```python
from collections import Counter
from itertools import combinations
from math import comb

D = (1,2,3,1,2,3,0,1,2,3,4,5,6)
R = range(13)
u,v = 14,15
def arc(r,h,i):
    a = 7*int(3 <= r < 6)+i
    b = 7*int(r>=3)+(i+D[r])%7
    return (b,a) if h else (a,b)

loc = {arc(r,h,i):(r,h,i) for r in R for h in range(2) for i in range(7)}
examples = (
    (14,6,8,13,0,7,11,10,9,3,2,1,5,12,15,4),
    (14,7,3,8,0,2,1,5,10,4,6,12,9,11,15,13))
def getprofile(x):
    p = bytearray(13)
    for a,b in enumerate(x):
        if (a,b) in loc:
            r,h,i = loc[a,b]
            assert not p[r] & (1<<h)
            p[r] |= 1<<h
    return bytes(p)

# Each digit is the mask of the two directed internal slots used by X;
# the complementary slots belong to Y. This acts on profiles, not phases.
def actions(matched):
    out = []
    for mul,delta,swap,uv in ((3,0,0,0),(1,1,0,0),(1,0,1,0),(1,0,0,1)):
        def vertex(i):
            layer,k = divmod(i,7)
            return 7*(layer^swap)+(mul*k+delta*layer)%7
        dest,tab = [],[]
        for r in R:
            a,b = map(vertex,arc(r,0,0))
            if uv:
                a,b = b,a
            s,h,_ = loc[a,b]
            dest.append(s)
            complement = swap ^ (uv and not matched)
            tab.append(tuple((( ((d&1)<<1)|(d>>1) ) if h else d)
                             ^ (3 if complement else 0) for d in range(4)))
        rev = sorted(R,key=dest.__getitem__)
        out.append(tuple((r,tab[r]) for r in rev))
    return out

def orbit(p,gens):
    seen = {p}
    Q = [p]
    for q in Q:
        for gen in gens:
            z = bytes(T[q[r]] for r,T in gen)
            if z not in seen:
                seen.add(z)
                Q.append(z)
    return seen

def profiles(matched):
    layer = (1,)*3+(-1,)*3+(0,)*7
    for X in combinations(R,3):
        others = [r for r in R if r not in X]
        for Y in combinations(others,3):
            if sum(layer[r] for r in X)-sum(layer[r] for r in Y)!=-int(matched):
                continue
            shared = [r for r in others if r not in Y]
            cross = [r for r in shared if r>=6]
            intra = [r for r in shared if r<6]
            n = len(cross)-int(not matched)
            if n<0 or n%2:
                continue
            for plus in combinations(cross,n//2):
                base = bytearray(13)
                for r in X: base[r]=3
                for r in cross: base[r]=1 if r in plus else 2
                for bits in range(1<<len(intra)):
                    for k,r in enumerate(intra):
                        base[r]=1+((bits>>k)&1)
                    yield bytes(base)

def phase_candidates(profile,matched,side):
    p = bytes(d^(3 if side else 0) for d in profile)
    slots = [(r,h) for r in R for h in range(2) if p[r]&(1<<h)]
    phase = -sum((1-2*h)*D[r] for r,h in slots)%7
    fixed = {u:v,7*side:u,v:7*(side^int(not matched))+phase}
    tail = [a for a in range(14) if a not in fixed]
    head = [b for b in range(14) if b not in fixed.values()]
    assert len(slots)==len(tail)==len(head)==13
    cols = [0]*39
    rec,covers = [],[]
    for s,(r,h) in enumerate(slots):
        for i in range(7):
            a,b = arc(r,h,i)
            if a not in tail or b not in head:
                continue
            idx = (s,13+tail.index(a),26+head.index(b))
            bit = 1<<len(rec)
            for c in idx: cols[c]|=bit
            covers.append(idx)
            rec.append((r,h,i,a,b))
    ban = [cols[a]|cols[b]|cols[c] for a,b,c in covers]
    mask = [(1<<a)|(1<<b)|(1<<c) for a,b,c in covers]
    privatephase = [-1]*13
    ans = []
    def visit(av,miss,sel,gaps):
        if not miss:
            assert gaps==14
            f = dict(fixed)
            phases = [-1]*13
            while sel:
                z=sel&-sel
                r,h,i,a,b=rec[z.bit_length()-1]
                sel^=z
                f[a]=b
                if p[r] in (1,2):
                    phases[r]=i
            ans.append((tuple(f[i] for i in range(16)),tuple(phases)))
            return
        best,n=0,1000
        m=miss
        while m:
            z=m&-m
            m^=z
            g=cols[z.bit_length()-1]&av
            k=g.bit_count()
            if k<n:
                best,n=g,k
                if k<=1: break
        while best:
            z=best&-best
            best^=z
            j=z.bit_length()-1
            r,h,i,a,b=rec[j]
            args=av&~ban[j],miss&~mask[j],sel|z
            if p[r]!=3:
                visit(*args,gaps)
            elif privatephase[r]<0:
                privatephase[r]=i
                visit(*args,gaps)
                privatephase[r]=-1
            else:
                d=(i-privatephase[r])%7
                d=min(d,7-d)
                if d and not gaps&(1<<d):
                    visit(*args,gaps|(1<<d))
    visit((1<<len(rec))-1,(1<<39)-1,0,0)
    return ans

def sh(i,t):
    return i if i>=14 else 7*(i//7)+(i+t)%7
def lineorbit(f):
    gs=[]
    for t in range(7):
        g=tuple(sh(f[sh(i,-t)],t) for i in range(16))
        gs.extend((g,tuple(g.index(i) for i in range(16))))
    return gs
def agree(f,g):
    return sum(a==b for a,b in zip(f,g))
def joinprofile(p,m):
    X,Y=[phase_candidates(p,m,s) for s in (0,1)]
    shared=[r for r in R if p[r] in (1,2)]
    pairs=list(combinations(shared,2))
    bad=[[0]*7 for _ in pairs]
    for j,(y,ph) in enumerate(Y):
        for k,(a,b) in enumerate(pairs):
            bad[k][(ph[a]-ph[b])%7] |= 1<<j
    total=0
    degrees=Counter()
    first=None
    for x,ph in X:
        yy=(1<<len(Y))-1
        for k,(a,b) in enumerate(pairs):
            yy &= ~bad[k][(ph[a]-ph[b])%7]
        degrees[yy.bit_count()]+=1
        total+=yy.bit_count()
        if yy and first is None:
            y=Y[(yy&-yy).bit_length()-1][0]
            F=lineorbit(x)+lineorbit(y)
            assert all(f[f[i]]!=i and f[i]!=i for f in F for i in range(16))
            assert all(agree(f,g)==int((i^1)!=j)
                       for (i,f),(j,g) in combinations(enumerate(F),2))
            first=(x,y)
    return len(X),len(Y),total,dict(sorted(degrees.items())),first

for m,expected,x in zip((True,False),(332640,341600),examples):
    seen=set()
    sizes=Counter()
    reps={}
    gens=actions(m)
    count=0
    for p in profiles(m):
        count+=1
        if p in seen: continue
        O=orbit(p,gens)
        assert not seen.intersection(O)
        seen.update(O)
        sizes[len(O)]+=1
        reps.setdefault(len(O),min(O))
    assert count==len(seen)==expected
    old=getprofile(x)
    print("matched" if m else "crossed","profile orbit size: number of classes",
          dict(sorted(sizes.items())),"total classes",sum(sizes.values()),flush=True)
    for p in dict.fromkeys([old]+[reps[k] for k in sorted(reps)]):
        print("profile",p.hex(),"affine class size",len(orbit(p,gens)),
              "X count, Y count, compatible pairs, Y-degree histogram, first pair:",
              joinprofile(p,m),flush=True)
```
