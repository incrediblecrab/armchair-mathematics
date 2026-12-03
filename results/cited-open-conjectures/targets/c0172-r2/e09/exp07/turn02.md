```python
from itertools import product
from collections import defaultdict, Counter
from functools import reduce
from operator import or_
from random import Random

# Keep the three-color condition face-local, not global. A face's wheel hub
# gets its *own* missing fourth color. Join actual masks before testing vertices.
I = range(5)
words = [w for w in product(range(4), repeat=5)
         if len(set(w)) == 3 and all(w[i] != w[i-1] for i in I)]
def wheel(r,h):
    return [(v,r[(i+1)%5],h) for i,v in enumerate(r)]
def tabulate(triangles, junction):
    adj = [set() for _ in range(9 if junction else 6)]
    for a,b,c in triangles:
        adj[a].update((b,c)); adj[b].update((a,c)); adj[c].update((a,b))
    T = {}
    for w in words:
        h = next(iter(set(range(4))-set(w)))
        states = set()
        for ext in ([(x,y,h,h) for x,y in product(range(4),repeat=2)]
                    if junction else [(h,)]):
            col = w+ext
            if any(len({col[a],col[b],col[c]}) != 3 for a,b,c in triangles):
                continue
            masks = tuple(reduce(or_,(1<<col[u] for u in nb),0) for nb in adj)
            if all(masks[v].bit_count() >= min(3,len(adj[v]))
                   for v in range(5,len(adj))):
                states.add(masks[:5])
        T[w] = states
    return T
C = tabulate(wheel(tuple(I),5),False)
J = tabulate(wheel((0,1,2,6,5),7)+wheel((0,5,6,3,4),8)+[(2,3,6)],True)
single = {w: next(i for i in I if w.count(w[i])==1) for w in words}
assert all(len(C[w])==1 and bool(J[w])==(single[w]!=0) for w in words)
cm = {w:next(iter(C[w])) for w in words}
assert all(all((a&b)==a for a,b in zip(cm[w],state))
           for w in words for state in J[w])
print("labeled (word,actual-mask-tuple) rows:",sum(map(len,C.values())),
      sum(map(len,J.values())),flush=True)

pent = [tuple(10+j for j in range(p,10,2)) for p in (0,1)]
pent += [(i,(i+1)%10,(i+2)%10,10+(i+2)%10,10+i) for i in range(10)]
def scaffold(slit):
    F=[]; k=20
    for f in pent:
        if 0 not in f: F.append(f)
        elif slit:
            F.append(tuple(k if v==0 else v for v in f)); k+=1
    return F

def portfolio(F):
    seen=set(); seq=[]; left=set(range(len(F)))
    while left:
        j=max(left,key=lambda j:(len(seen.intersection(F[j])),-j))
        left.remove(j)
        f=F[j]
        old=[i for i in I if f[i] in seen]
        new=[i for i in I if f[i] not in seen]
        lookup=defaultdict(list)
        for w in words:
            if not seen and tuple(dict.fromkeys(w))!=(0,1,2): continue
            lookup[tuple(w[i] for i in old)].append(
                (tuple((f[i],w[i]) for i in new),single[w],cm[w]))
        seq.append((j,tuple(f[i] for i in old),lookup))
        seen.update(f)
    col=[-1]*(max(seen)+1); profile=[None]*len(F); s=[-1]*len(F)
    counts=[0,0]; P={}; example=None
    def visit(i):
        nonlocal example
        if i==len(seq):
            counts[0]+=1
            m=[0]*len(col)
            for f,mf in zip(F,profile):
                for v,a in zip(f,mf): m[v]|=a
            if any(m[v].bit_count()<3 for v in seen): return
            counts[1]+=1
            p=tuple(s)
            if p not in P: P[p]=1
            if example is None:
                example=(tuple(col[v] for v in sorted(seen)),p,
                         tuple(m[v] for v in sorted(seen)))
            return
        j,old,lookup=seq[i]
        for new,t,mf in lookup.get(tuple(col[v] for v in old),()):
            for v,z in new: col[v]=z
            s[j]=t; profile[j]=mf
            visit(i+1)
    visit(0)
    return list(P),counts,example

# For each orientation vector q, a witness p works if p_i != q_i on
# every junction. Declaring even caps to be junctions only makes this harder.
def cover(P,n):
    k=n//2
    tail=list(product(I,repeat=n-k)); full=(1<<len(tail))-1
    accepts=[]
    for j in range(n-k):
        masks=[bytearray((len(tail)+7)//8) for _ in I]
        for t,q in enumerate(tail): masks[q[j]][t//8] |= 1<<(t%8)
        accepts.append([full^int.from_bytes(b,'little') for b in masks])
    suf={}
    for p in P:
        s=p[k:]
        if s not in suf:
            suf[s]=reduce(int.__and__,(accepts[j][v] for j,v in enumerate(s)),full)
    S=[suf[p[k:]] for p in P]
    allp=(1<<len(P))-1
    pre=[]
    for i in range(k):
        masks=[bytearray((len(P)+7)//8) for _ in I]
        for t,p in enumerate(P): masks[p[i]][t//8] |= 1<<(t%8)
        pre.append([allp^int.from_bytes(b,'little') for b in masks])
    good=0; hole=None
    def walk(prefix,avail):
        nonlocal good,hole
        d=len(prefix)
        if not avail:
            if hole is None: hole=prefix+(0,)*(n-d)
        elif d<k:
            for j in I: walk(prefix+(j,),avail & pre[d][j])
        else:
            u=0
            while avail and u!=full:
                b=avail & -avail
                u |= S[b.bit_length()-1]; avail ^= b
            good+=u.bit_count()
            if hole is None and u!=full:
                miss=full^u
                hole=prefix+tail[(miss & -miss).bit_length()-1]
    walk((),allp)
    return good,5**n,hole

for slit in (False,True):
    F=scaffold(slit); P,counts,example=portfolio(F)
    print("slit" if slit else "deleted","proper face-tricolored / all-cap satisfied mod S4",
          counts,"distinct singleton vectors",len(P),"first certificate",example,flush=True)
    Random(1405).shuffle(P)
    for size in sorted({min(512,len(P)),min(4096,len(P)),len(P)}):
        ans=cover(P[:size],len(F))
        print("vectors used",size,"covered / total / first uncovered",ans,flush=True)
        if ans[0]==ans[1]: break
```
