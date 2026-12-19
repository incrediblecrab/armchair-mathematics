```python
from collections import Counter, deque
from functools import cache
from itertools import permutations, product

# Compare OPEN signatures without assuming the specified sector embedding
# is the only possible embedding. Only close a word when that embedding
# actually gives a simple near-triangulation.
C = range(4)
sat = tuple(15 if m.bit_count() >= 3 else m for m in range(16))
pool, ids = [], {}
def intern(rows):
    by = {}
    for l,r,x,y,p,q in rows:
        m = sat[x] | (sat[y]<<4) | (sat[p]<<8) | (sat[q]<<12)
        by.setdefault((l,r),set()).add(m)
    out = []
    for (l,r),ms in sorted(by.items()):
        best = []
        for m in sorted(ms,key=lambda m:(-m.bit_count(),m)):
            if not any((m&b)==m for b in best):
                best.append(m)
        out.extend((l,r,m&15,(m>>4)&15,(m>>8)&15,m>>12) for m in sorted(best))
    key = tuple(out)
    if key not in ids:
        ids[key]=len(pool)
        pool.append(key)
    return ids[key]

def unit(d,e):
    rows = []
    for l,r in product(C,repeat=2):
        c = [0,e,l,r]
        N = [{2,3},{2,3},{0,1},{0,1}]
        if d>=0:
            N[2].add(3); N[3].add(2)
        for k in (0,1):
            if d>=0 and d&(1<<k):
                if len({c[k],l,r})<3:
                    break
                for i in (k,2,3):
                    N[i].add(len(c))
                c.append(6-c[k]-l-r)
        else:
            p,q,x,y = (sum(1<<j for j in {c[i] for i in nn}) for nn in N)
            rows.append((l,r,x,y,p,q))
    return intern(rows)

@cache
def append(A,B,t):
    by=[[] for _ in C]
    for s,r,z,w,u,v in pool[B]:
        by[s].append((r,z,w,u,v))
    return intern((l,r,x,w,p|u,q|v)
                  for l,s,x,y,p,q in pool[A] for r,z,w,u,v in by[s]
                  if (y|z).bit_count()>=t)

maps=[(f,tuple(sum(1<<f[i] for i in C if (m>>i)&1) for m in range(16)))
      for f in permutations(C)]
@cache
def transpose(A,B):
    rows=[[],[]]
    for e,J in enumerate((A,B)):
        for l,r,x,y,p,q in pool[J]:
            for f,m in maps:
                if f[l]==0 and f[r] in (0,1):
                    rows[f[r]].append((f[0],f[e],m[p],m[q],m[x],m[y]))
    return tuple(intern(rr) for rr in rows)

units=[tuple(unit(d,e) for e in (0,1)) for d in C]
tiles={(True,True,unit(-1,0),unit(-1,1),1,0):"_"}
paths=set()
queue=deque((A,B,1,str(i)) for i,(A,B) in enumerate(units))
while queue:
    A,B,n,w=queue.popleft()
    if (A,B,n) in paths:
        continue
    paths.add((A,B,n))
    tiles.setdefault((False,False,A,B,0,0),"V"+w)
    d=int(w[0])
    tiles.setdefault((n==1 and not(d&1),n==1 and not(d&2),
                      *transpose(A,B),0,int(n==1)),"H"+w)
    for d,(U,V) in enumerate(units):
        queue.append((append(A,U,3),append(B,V,3),2,w+str(d)))

def reach(tagged):
    gens = {k if tagged else k[:4]+(0,0):a for k,a in tiles.items()}
    words = {(*k,1):(a,) for k,a in gens.items()}
    queue=deque(words)
    transitions=0
    while queue:
        key=queue.popleft()
        l,r,A,B,g,h,n=key
        for (s,z,U,V,d,e),a in gens.items():
            G,H=g+d,h+e
            if tagged and G+max(0,H-1)>1:
                continue
            t=2 if r and s else 3
            k=l,z,append(A,U,t),append(B,V,t),G,H,min(3,n+1)
            transitions+=1
            if k not in words:
                words[k]=words[key]+(a,)
                queue.append(k)
    return words,transitions

def threshold(l,r):
    return 2 if l and r else 3

@cache
def accepts(A,t):
    return any(l==r and (x|y).bit_count()>=t and p==q==15
               for l,r,x,y,p,q in pool[A])

eligible,te=reach(True)
allopen,ta=reach(False)
allowed = {}
for (l,r,A,B,g,h,n),w in eligible.items():
    if n==3:
        t=threshold(l,r)
        pred=accepts(A,t),accepts(B,t)
        assert any(pred),w
        allowed.setdefault((t,A,B),pred)

@cache
def rowgroups(A):
    by={}
    for l,r,x,y,p,q in pool[A]:
        by.setdefault((l,r),[]).append(x|(y<<4)|(p<<8)|(q<<12))
    return by

@cache
def contained(A,B):
    # Every possibility in A is met or simultaneously improved in B.
    a,b=rowgroups(A),rowgroups(B)
    return all(any((m&v)==m for v in b.get(k,())) for k,ms in a.items() for m in ms)

full={(threshold(l,r),A,B):w for (l,r,A,B,_,_,n),w in allopen.items() if n==3}
counts=Counter()
left=[]
for (t,A,B),w in full.items():
    if (t,A,B) in allowed:
        counts["same eligible signature"]+=1
    elif any(s>=t and ((x and contained(U,A)) or (y and contained(V,B)))
             for (s,U,V),(x,y) in allowed.items()):
        counts["dominated by eligible certificate in a pole case"]+=1
    else:
        left.append(w)
print("Tagged and unrestricted open BFS: states, transitions:",
      (len(eligible),te),(len(allopen),ta))
print("Distinct closure-input signatures among eligible vs unrestricted open strips:",
      len(allowed),len(full))
print("Transfer comparison:",dict(counts),"uncovered:",len(left),left[:10])

# One-sector H quotients identify the two side vertices. Give their common
# vertex color 0, path vertex j color 1+(j mod 3), and each tip the missing
# triangle color. Check every possible non-boundary neighborhood by period
# and the two adjacent digits, and both endpoint types by their sole digit.
def pc(i):
    return 1+i%3
def tip(i):
    return 6-pc(i)-pc(i+1)
def good(colors):
    return len(set(colors))>=min(3,len(colors))
interior=endpoints=hub=0
for i,a,b in product(range(3),C,C):
    colors=[0,pc(i-1),pc(i+1)]+[tip(i-1)]*a.bit_count()+[tip(i)]*b.bit_count()
    assert good(colors)
    interior+=1
for i,d,side in product(range(3),C,(0,1)):
    assert good([0,pc(i+1-side)]+[tip(i)]*d.bit_count())
    assert len({0,pc(i),pc(i+1),tip(i)})==4
    endpoints+=1
for d in C:
    assert good([pc(0),pc(1)]+[tip(0)]*d.bit_count())
    hub+=1
assert len({pc(0),pc(1),pc(2)})==3
print("Single H sector: interior / endpoint / one-edge hub types checked:",
      interior,endpoints,hub,"; longer hubs see the first three path colors.")
```
