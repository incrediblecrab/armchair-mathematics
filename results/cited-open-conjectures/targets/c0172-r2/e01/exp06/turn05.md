```python
from itertools import product, combinations
from collections import Counter
from time import monotonic
from pysat.solvers import Solver

# Close the gap in turn 4: a nonempty proper-suffix relation is not enough.
# Intersect each minimal relation with the ACTUAL partially marked outer band.
def perm(t):
    p = list(dict.fromkeys(t))
    p += sorted(set(range(4)) - set(p))
    return tuple(p.index(c) for c in range(4))

def canon(t):
    p = perm(t)
    return tuple(p[c] for c in t)

def faces(k):
    j, fs = 0, []
    for i,d in enumerate(k):
        for h in range(d):
            fs.append((i, 5+j%5, 5+(j+1)%5))
            j += 1
        fs.append((i, (i+1)%5, 5+j%5))
    return fs

K = [k for k in product(range(5), repeat=5) if sum(k)==5 and
     k==min(k[h:]+k[:h] for h in range(5))]
A = list(product(range(4), repeat=5))
R = [r for r in A if all(r[i]!=r[i-1] for i in range(5))]
T = sorted(set(map(canon,R)))
ti = {t:i for i,t in enumerate(T)}
def bit(i,c):
    return 1 << (4*i+c)
def query(t, cross, p=(0,1,2,3)):
    q = 0
    for i in range(5):
        seen = {t[i-1], t[(i+1)%5], *cross[i]}
        if t[i] not in seen:
            q |= sum(bit(i,p[c]) for c in range(4) if c!=t[i] and c not in seen)
    return q

ids, covers, n = [], [], 0
for t in T:
    choices = []
    for i in range(5):
        cs = sorted(set(range(4))-{t[i-1],t[i],t[(i+1)%5]})
        choices.append([sum(bit(i,c) for j,c in enumerate(cs) if s>>j&1)
                        for s in range(1<<len(cs))])
    qs = list(map(sum,product(*choices)))
    ids.append({q:n+j for j,q in enumerate(qs)})
    covers.append({q:sum(1<<(n+j) for j,v in enumerate(qs) if not q&v) for q in qs})
    n += len(qs)
base = 0
for i,t in enumerate(T):
    if len(set(t))==3:
        c, = set(range(4))-set(t)
        base |= covers[i][query(t,[(c,)]*5)]
assert n==960 and base.bit_count()==160

narrow = (0,0,1,0,4)
balanced = (1,1,1,1,1)
alphabets = {'width<=2':[k for k in K if max(k)<=2],
             'narrow+balanced':[narrow,balanced]}
meta = [(r,ti[canon(r)],perm(r)) for r in R]
trans = {}
for k in set().union(*alphabets.values()):
    e = {(v,w-5) for f in faces(k) for v in f for w in f if v<5<=w}
    a = [[j for ii,j in e if ii==i] for i in range(5)]
    b = [[i for i,jj in e if jj==j] for j in range(5)]
    pairs = {}
    for it,t in enumerate(T):
        for r,ir,p in meta:
            if all(t[i]!=r[j] for i,j in e):
                l = query(t,[[r[j] for j in z] for z in a])
                v = query(r,[[t[i] for i in z] for z in b],p)
                out = covers[it][l]
                pairs[out] = pairs.get(out,0) | 1<<ids[ir][v]
    trans[k] = list(pairs.items())

tabs=[]
for h in range(1,5):
    dest=[0]*n
    for i,t in enumerate(T):
        r=t[h:]+t[:h]
        p,j=perm(r),ti[canon(r)]
        for q,pos in ids[i].items():
            v=sum(bit((a-h)%5,p[c]) for a,c in product(range(5),range(4))
                  if q&bit(a,c))
            dest[pos]=1<<ids[j][v]
    tab=[]
    for a in range(0,n,8):
        row=[0]
        for x in dest[a:a+8]:
            row += [v|x for v in row]
        tab.append(row)
    tabs.append(tab)
def orbit(s):
    buf=s.to_bytes(n//8,'little')
    ans=[s]
    for tab in tabs:
        v=0
        for row,x in zip(tab,buf):
            v |= row[x]
        ans.append(v)
    return ans

chains={}
for name,alpha in alphabets.items():
    D={base}
    cache={}
    for depth in range(1,15):
        cand=D.copy()
        for s in D:
            for k in alpha:
                v=0
                for out,test in trans[k]:
                    if test&s:
                        v |= out
                if v not in cand:
                    if v not in cache:
                        cache[v]=orbit(v)
                    cand.update(cache[v])
        minimal=[]
        for s in sorted(cand,key=int.bit_count):
            if not any(z&s==z for z in minimal):
                minimal.append(s)
        new=set(minimal)
        if new==D:
            break
        D=new
    else:
        raise AssertionError('no closure')
    print(name,'shapes',len(alpha),'fixed depth',depth,'minimal relations',len(D),flush=True)
    chains[name]=D

ALL=(1<<1024)-1
sub=[sum(1<<m for m in range(1024) if not m&~r) for r in range(1024)]
clear=[sum(15<<(4*i) for i in range(5) if s>>i&1) for s in range(32)]
dest=[{q:[row[q&~v] for v in clear] for q in row} for row in ids]
stats={name:Counter() for name in chains}
for k in K:
    fs=faces(k)
    inc=[sum(1<<j for j,f in enumerate(fs) if v in f) for v in range(10)]
    nb=[sorted({w for f in fs if v in f for w in f if w!=v}) for v in range(10)]
    need=[ALL ^ sub[1023^z] for z in inc]
    groups={}
    for m in range(1024):
        h=sum(1<<i for i in range(5) if m&inc[5+i])
        groups[h]=groups.get(h,0) | 1<<m
    bc=[[v for v in nb[5+i] if v<5] for i in range(5)]
    reach=[0]*n
    for it,t in enumerate(T):
        for a in A:
            x=a+t
            rain=sum(1<<j for j,(u,v,w) in enumerate(fs)
                     if len({x[u],x[v],x[w]})==3)
            masks=sub[rain]
            for v in range(5):
                if len({x[w] for w in nb[v]})<3:
                    masks &= need[v]
                    if not masks:
                        break
            if masks:
                q=query(t,[[a[j] for j in z] for z in bc])
                ds=dest[it][q]
                for h,group in groups.items():
                    reach[ds[h]] |= masks&group
    for name,D in chains.items():
        misses=0
        for s in D:
            z=s
            yes=0
            while z and yes!=ALL:
                b=z&-z
                yes |= reach[b.bit_length()-1]
                z-=b
            no=ALL^yes
            misses |= no
            st=stats[name]
            st['shape,relation pairs']+=1
            st['failed pairs']+=bool(no)
            st['failed triples']+=no.bit_count()
        st['outer shape,mask pairs good for ALL words']+=1024-misses.bit_count()
for name,st in stats.items():
    print(name,dict(st),flush=True)

# Exact independent check on the two-sleeve empty STRONG frontier from turn 4.
# All marks, including cap marks, vary independently. A verified coloring for a
# subcube is a certificate for every assignment in it. Split only if necessary.
def exact(word, sec=8):
    fs=[]
    for layer,(k,h) in enumerate(word):
        fs.extend(tuple(5*layer+((v-h)%5 if v<5 else v) for v in f) for f in faces(k))
    p=5*len(word)
    center=p+5
    fs += [(p+i,p+(i+1)%5,center) for i in range(5)]
    N=center+1
    F=len(fs)
    nb=[{w for f in fs if v in f for w in f if w!=v} for v in range(N)]
    inc=[{j for j,f in enumerate(fs) if v in f} for v in range(N)]
    assert min(map(len,nb))>=3
    def X(v,c): return 1+4*v+c
    def rain(j): return 1+4*N+j
    def credit(j): return 1+4*N+F+j
    cnf=[]
    for v in range(N):
        cnf.append([X(v,c) for c in range(4)])
        cnf.extend([-X(v,c),-X(v,d)] for c,d in combinations(range(4),2))
        for pair in combinations(range(4),2):
            cnf.append([credit(j) for j in inc[v]]+
                       [X(w,c) for w in nb[v] for c in range(4) if c not in pair])
    for j,f in enumerate(fs):
        for u,v in combinations(f,2):
            cnf.extend([-rain(j),-X(u,c),-X(v,c)] for c in range(4))
    cnf.append([X(0,0)])
    # Full cubes are disjoint by construction. Verify each SAT leaf directly.
    leaves=Counter()
    mass=0
    start=monotonic()
    with Solver(name='g4',bootstrap_with=cnf) as sol:
        stack=[(frozenset(),frozenset())]
        while stack:
            if monotonic()-start>sec:
                return ('incomplete',sum(leaves.values()),mass,1<<F)
            on,off=stack.pop()
            ass=[rain(j) for j in range(F) if j not in off]
            ass.extend(-credit(j) for j in range(F) if j not in on)
            if sol.solve(assumptions=ass):
                pos=set(sol.get_model())
                x=[next(c for c in range(4) if X(v,c) in pos) for v in range(N)]
                assert all(len({x[v] for v in f})==3 for j,f in enumerate(fs) if j not in off)
                assert all(inc[v]&on or len({x[w] for w in nb[v]})>=3 for v in range(N))
                d=len(on)+len(off)
                leaves[d]+=1
                mass+=1<<(F-d)
            else:
                core=set(sol.get_core())
                split=next((j for j in range(F) if rain(j) in core and -credit(j) in core),None)
                if split is None:
                    m=on|{j for j in range(F) if rain(j) in core}
                    assert not m&off
                    return ('UNSAT actual mask',sorted(m),'faces',fs)
                stack.extend([(on|{split},off),(on,off|{split})])
    assert mass==1<<F
    return ('all',mass,'leaf depth histogram',sorted(leaves.items()))

k0=(0,0,0,2,3)
critical=[(k0,0),(narrow,2)]
print('critical',critical,exact(critical,20),flush=True)
for k in (narrow,balanced,k0):
    for h in range(5):
        w=[(k,0),(k0,h),(narrow,2)]
        print('prepended',w,exact(w,4),flush=True)
```
