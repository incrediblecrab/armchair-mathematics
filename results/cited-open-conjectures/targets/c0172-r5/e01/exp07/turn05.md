```python
from itertools import product, combinations
from functools import cache
from collections import deque, Counter
from time import monotonic

# No files from previous runs are needed.
C = range(4)
bit = (1,2,4,8)
sat = tuple(15 if m.bit_count() >= 3 else m for m in range(16))
def J(a,b): return sat[a|b]
def pack(a,b,l,r): return a | b<<4 | l<<8 | r<<12
def unpack(v): return v&15, (v>>4)&15, (v>>8)&15, v>>12

def maximal(rows):
    out = []
    for v in sorted(set(rows),key=lambda x:(-x.bit_count(),x)):
        if not any(v&w == v for w in out): out.append(v)
    return tuple(out)

@cache
def path(g,h,x,y,d):
    if len(d)==1:
        m=int(d)
        if (m&1 and len({g,x,y})<3) or (m&2 and len({h,x,y})<3): return ()
        return maximal(pack(sat[bit[x]|bit[y]|u],sat[bit[x]|bit[y]|v],
                            sat[bit[g]|bit[h]|bit[y]|u|v],
                            sat[bit[g]|bit[h]|bit[x]|u|v])
                       for u in (bit if m&1 else (0,))
                       for v in (bit if m&2 else (0,)))
    rows=set()
    for z in C:
        for a,b,l,k in map(unpack,path(g,h,x,z,d[:-1])):
            for A,B,K,r in map(unpack,path(g,h,z,y,d[-1])):
                if J(k,K)==15: rows.add(pack(J(a,A),J(b,B),l,r))
    return maximal(rows)

digits='0123'
basis='00 01 02 03 10 11 20 22 30 33 000 001 002 003 010 020 100 200 300 333 0000'.split()
orbits=[q for q in product(C,repeat=4)
        if tuple(dict.fromkeys(q))==tuple(range(len(set(q))))]
@cache
def profile(d): return tuple(path(*q,d) for q in orbits)
def below(d,e):
    return all(all(any(v&w==v for w in B) for v in A)
               for A,B in zip(profile(d),profile(e)))
assert all(any(below(e,d) for e in basis)
           for d in [a+b for a,b in product(digits,repeat=2)]+[a+b for a in basis for b in digits])
assert below('33','3333')
print("Rechecked all-length guarded-path basis and fully marked even/odd reduction.",flush=True)

# A sufficient closed-walk certificate that works for multiple gap modes
# simultaneously. Require the corners p,s,t of EVERY gap to be distinct,
# even when there is no gap triangle. Check s using its current wedge plus
# p (a neighbor in the previous wedge). Normally t must already see three
# colors in its own wedge. The hub accumulates its actual wedge masks.
#
# Exception: V0 and V1 have a base-degree-two tip. Require its two
# neighbors to differ. For gap modes -,E,F,D this suffices: each nonempty
# gap has a free ear/mark whose color can complete BOTH incident deficient
# tips, since their two neighbor-color pairs share the separator color s.
# When there are no such deficient tips even bare B gaps are allowed.
seams=[(s,p) for s,p in product(C,repeat=2) if s!=p]
rep=[seams.index(x) for x in ((0,1),(1,0),(1,2))]
hm=tuple(sorted(set(sat)))
N=len(hm)
low=(1<<N)-1
down={a:sum(1<<i for i,b in enumerate(hm) if b&a==b) for a in hm}
identity=tuple(1<<(i*N) for i in rep)
def dominated(a,b): return all(x&y==x for x,y in zip(a,b))

@cache
def wedge(q,s,t,z):
    o,d=q
    if o=='V': return tuple(map(unpack,path(0,t,s,z,d)))
    return tuple((a,b,l,r) for l,r,a,b in map(unpack,path(s,z,0,t,d)))

@cache
def local(q,i):
    s,p=seams[i]
    out=[]
    need=2 if q in (('V','0'),('V','1')) else 3
    for j,(z,t) in enumerate(seams):
        if t in (p,s): continue
        masks={a for a,b,l,r in wedge(q,s,t,z) if b.bit_count()>=need and J(l,bit[p])==15}
        if masks: out.append((j,masks))
    return out

@cache
def block(q,i,hs):
    # Downward closure permits constant-time entrywise domination.
    starts=[a for k,a in enumerate(hm) if hs>>k&1]
    starts=[a for a in starts if not any(a!=b and a&b==a for b in starts)]
    v=0
    for j,ms in local(q,i):
        w=0
        for a in starts:
            for b in ms: w |= down[J(a,b)]
        v |= w<<(N*j)
    return v

@cache
def extend(R,q):
    out=[]
    for row in R:
        v=i=0
        while row:
            hs=row&low
            if hs: v |= block(q,i,hs)
            i+=1
            row >>= N
        out.append(v)
    return tuple(out)

def trace(R):
    return any(row>>(j*N+hm.index(15))&1 for row,j in zip(R,rep))

def insert(D,R,w):
    if any(dominated(S,R) for S in D): return False
    for S in [S for S in D if dominated(R,S)]: del D[S]
    D[R]=w
    return True

failures=set()
successful=[]
endtime=monotonic()+195
def exhaust(name,alphabet):
    # It suffices to retain the inclusion-minimal products: right
    # multiplication and the saturated diagonal test are monotone.
    one={}
    for q in alphabet: insert(one,extend(identity,q),(q,))
    gens=[w[0] for w in one.values()]
    cur=one
    limits=[len(cur)]
    for n in (2,3):
        nxt={}
        for R,w in cur.items():
            for q in gens:
                Z=extend(R,q)
                if n==3 and not trace(Z):
                    failures.add(w+(q,))
                    print(name,"no sufficient walk",w+(q,),flush=True)
                    return
                insert(nxt,Z,w+(q,))
        cur=nxt
        limits.append(len(cur))
    todo=deque(cur)
    checked=0
    while todo:
        R=todo.popleft()
        if R not in cur: continue
        w=cur[R]
        for q in gens:
            Z=extend(R,q)
            checked+=1
            if not trace(Z):
                failures.add(w+(q,))
                print(name,"no sufficient walk",w+(q,),flush=True)
                return
            if insert(cur,Z,w+(q,)): todo.append(Z)
        if monotonic()>endtime or len(cur)>4000:
            print(name,"closure incomplete",len(cur),checked,flush=True)
            return
    successful.append((name,tuple(gens)))
    print(name,"ALL lengths >=3 accepted; alphabet",len(alphabet),"minimal generators",gens,
          "minimal products at lengths 1,2,3",limits,
          "final inductive basis",len(cur),"checked extensions",checked,flush=True)

core=[('V','3'),('H','33'),('H','3')]
full=[(o,d) for o in 'VH' for d in ('3','33','333')]
allq=[(o,d) for o in 'VH' for d in list(digits)+basis]
ordinary=[q for q in allq if q not in [('V','0'),('V','1')]]
for name,alpha in [('original three sectors, ALL gap modes',core),
                   ('fully marked, ALL path lengths and gap modes',full),
                   ('all non-degree-two-tip sectors, ALL gap modes',ordinary),
                   ('all sectors, gaps -,E,F,D',allq)]:
    if monotonic()<endtime: exhaust(name,alpha)

# A dominated generator can be added to any successfully closed alphabet.
for name,gens in successful:
    covered=[q for q in ordinary if any(dominated(extend(identity,g),extend(identity,q)) for g in gens)]
    print("nondeficient representatives covered by",name,":",len(covered),"of",len(ordinary),
          "omitted",sorted(set(ordinary)-set(covered)),flush=True)

# Failure of the sufficient criterion is NOT rejection. On each such word
# test actual graphs directly, including bare edges and the degree change.
from pysat.solvers import Solver
def graph(word,modes):
    adj={}
    def edge(a,b):
        assert a!=b
        adj.setdefault(a,set()).add(b); adj.setdefault(b,set()).add(a)
    for i,((o,d),mode) in enumerate(zip(word,modes)):
        s=('s',i); z=('s',(i+1)%len(word)); p=('t',(i-1)%len(word)); t=('t',i); h=('h',)
        g,k,x,y=(h,t,s,z) if o=='V' else (s,z,h,t)
        vs=[x]+[('x',i,j) for j in range(1,len(d))]+[y]
        for v in vs: edge(g,v); edge(k,v)
        for j,(a,b,m) in enumerate(zip(vs,vs[1:],map(int,d))):
            edge(a,b)
            for u,flag in ((g,1),(k,2)):
                if m&flag:
                    for v in (a,b,u): edge(('m',i,j,flag),v)
        if mode!='-': edge(p,t)
        if mode in 'ED':
            for v in (p,t): edge(('e',i),v)
        if mode in 'FD':
            for v in (p,s,t): edge(('f',i),v)
    return adj

def exact(G):
    V=sorted(G)
    X={v:tuple(1+4*i+c for c in C) for i,v in enumerate(V)}
    clauses=[[X[('h',)][0]]]
    for v in V:
        clauses.append(list(X[v]))
        clauses.extend([-a,-b] for a,b in combinations(X[v],2))
        for bad in combinations(C,min(3,len(G[v]))-1):
            clauses.append([X[u][c] for u in G[v] for c in C if c not in bad])
    with Solver(name='g3',bootstrap_with=clauses) as sol:
        if not sol.solve(): return False
        pos=set(sol.get_model())
        col={v:next(c for c in C if X[v][c] in pos) for v in V}
        assert all(len({col[u] for u in G[v]})>=min(3,len(G[v])) for v in V)
        return True

for word in sorted(failures,key=lambda w:(len(w),w)):
    n=len(word)
    modes=product('-BEFD',repeat=n) if n<=4 else [m*n for m in '-BEFD']
    count=0
    for m in modes:
        G=graph(word,m)
        if not exact(G):
            print("EXACT REJECT",word,''.join(m),"adjacency",sorted((v,sorted(G[v])) for v in G),flush=True)
            break
        count+=1
    else:
        print("Unrestricted SAT, witnesses checked at every vertex:",word,count,"gap words accepted",flush=True)
```
