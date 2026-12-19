```python
from itertools import combinations, permutations
from collections import Counter, defaultdict
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

# Exact joint LP sieve. For each incidence L<H keep joint masses on
# (b_L,c_H), not merely a product of the separate height averages.
# This makes both numerical tests linear. Couple the masses by local
# plane packings conditional on c_H, and line packings conditional on b_L.
def mask(s): return sum(1<<(int(c)-1) for c in s)
def sub(s,t): return s&t==s
P=[1<<i for i in range(8)]
L=[s|t for s,t in combinations(P,2)]
pairs=list(map(mask,("15","26","37","48")))
quads={s|t for s,t in combinations(pairs,2)}-{mask("1357")}
H=sorted(quads|{sum(t) for t in combinations(P,3) if not any(sub(sum(t),h) for h in quads)})
flats=[0]+P+L+H+[255]
LH={i:[h for h in H if sub(i,h)] for i in L}
HL={h:[i for i in L if sub(i,h)] for h in H}
def image(s,f):return sum(1<<f[i] for i in range(8) if s>>i&1)
aut=[{s:image(s,f) for s in L} for f in permutations(range(8)) if {image(s,f) for s in quads}==quads]
cop={i:{j for h in LH[i] for j in HL[h]} for i in L}
def C2(x):return x*(x-1)//2
def C3(x):return x*(x-1)*(x-2)//6
def name(s):return ''.join(str(i+1) for i in range(8) if s>>i&1)
planePacks={h:[tuple(i for i in HL[h] if i&q) for q in P if q&h]+
            [(i,j) for i,j in combinations(HL[h],2) if not i&j] for h in H}

packs=set()
for U in [0]+P+L:
    for G in H+[255]:
        if not sub(U,G):continue
        S=[s for s in L+H if s!=U and s!=G and sub(U,s) and sub(s,G)]
        def gen(a,used,x):
            if x and all((s^U)&used for s in S):
                rr=[(s,1) for s in x]
                if U in L and len(x)>1:rr.append((U,1-len(x)))
                if G!=255:rr.append((G,-1))
                packs.add((13 if G==255 else 0,tuple(sorted(rr))))
            for k in range(a,len(S)):
                if not (S[k]^U)&used:gen(k+1,used|(S[k]^U),x+(S[k],))
        gen(0,0,())
packs=sorted(packs)

def matching(m):
    seen=set()
    def gen(a,used,load,B):
        key=tuple(sorted(B))
        if key not in seen:
            seen.update(tuple(sorted((f[i],b) for i,b in B)) for f in aut)
            yield key
        for j in range(a,28):
            i=L[j]
            if used&i or any(i in cop[s] for s,b in B):continue
            for b in range(m//2+1,min(m,13-load)+1):
                yield from gen(j+1,used|i,load+b,B+[(i,b)])
    yield from gen(0,0,0,[])

def solve(m,B,fixT=0):
    lo={s:0 for s in L+H}; hi={s:m//2 if s in LH else m for s in L+H}
    for i,b in B:lo[i]=hi[i]=b
    if fixT:lo[fixT]=hi[fixT]=m
    while True:
        changed=False
        for cap,row in packs:
            slack=cap-sum(w*(lo[s] if w>0 else hi[s]) for s,w in row)
            if slack<0:return 'pack',-1
            for s,w in row:
                if w>0 and hi[s]>lo[s]+slack//w:
                    hi[s]=lo[s]+slack//w;changed=True
                if w<0 and lo[s]<hi[s]-slack//(-w):
                    lo[s]=hi[s]-slack//(-w);changed=True
        if not changed:break
    # Sparse affine expressions, with index -1 denoting the constant 1.
    ub=[];rr=[];cc=[];dd=[];rhs=[];strong=[]
    def var(u):ub.append(u);return len(ub)-1
    def add(terms,cap=0,eq=False):
        z=defaultdict(int)
        for j,w in terms:z[j]+=w
        cap-=z.pop(-1,0)
        z={j:w for j,w in z.items() if w}
        for sign in ((1,-1) if eq else (1,)):
            if sign*cap>=sum(max(0,sign*w)*ub[j] for j,w in z.items()):continue
            r=len(rhs);rhs.append(sign*cap)
            for j,w in z.items():rr.append(r);cc.append(j);dd.append(sign*w)
    dom={s:list(range(lo[s],hi[s]+1)) for s in L+H}
    ix={s:{t:(-1 if lo[s]==hi[s] else var(1)) for t in dom[s]} for s in L+H}
    for s in L+H:
        if hi[s]>lo[s]:add([(v,1) for v in ix[s].values()],1,True)
    def h(s,w):return [(j,t*w) for t,j in ix[s].items()]
    for cap,row in packs:
        if sum(w*(hi[s] if w>0 else lo[s]) for s,w in row)>cap:
            add([z for s,w in row for z in h(s,w)],cap)
    # Feasible actual point weights on the nine long lower intervals.
    for U in [0]+P:
        out=[s for s in P if s!=U]
        y={s:var(13) for s in out}
        add([(j,1) for j in y.values()],13)
        for s in L+H:
            if sub(U,s):
                add(h(s,1)+[(y[q],-1) for q in out if q&s])
    loss=[];vloss=[]
    for f in H:
        loss += [(j,C3(c)) for c,j in ix[f].items()]
        vloss += [(j,c**3) for c,j in ix[f].items()]
    joint={}
    for i in L:
        k=len(LH[i])
        for b,j in ix[i].items():
            loss.append((j,(12+(k-1)*b)*C2(b)-(k-1)*C3(b)))
            vloss.append((j,39*b*b+2*(k-1)*b**3))
        for f in LH[i]:
            D={}
            for b in dom[i]:
                low=max([lo[f]]+[b+sum(lo[l] for l in A if l!=i) for A in planePacks[f] if i in A])
                for c in dom[f]:
                    if c>=low:
                        D[b,c]=(ix[f][c] if len(dom[i])==1 else ix[i][b] if len(dom[f])==1 else var(1))
            joint[i,f]=D
            if len(dom[i])>1 or len(dom[f])>1:
                for b,j in ix[i].items():add([(v,1) for (a,c),v in D.items() if a==b]+[(j,-1)],eq=True)
                for c,j in ix[f].items():add([(v,1) for (a,t),v in D.items() if t==c]+[(j,-1)],eq=True)
            for (b,c),v in D.items():
                loss.append((v,-C2(b)*c));vloss.append((v,-3*b*b*c))
        for b,j in ix[i].items():
            add([(v,c) for f in LH[i] for (t,c),v in joint[i,f].items() if t==b]+[(j,-13-(k-1)*b)])
    for f in H:
        for A in planePacks[f]:
            for c,j in ix[f].items():
                add([(v,b) for i in A for (b,t),v in joint[i,f].items() if t==c]+[(j,-c)])
    add([(j,-w) for j,w in loss],-221)
    add(vloss,2196)
    # Exact upper bound for the common RHS tightening tau. A feasible
    # integral hit permits tau=0. Only reject with a negative integer
    # dual numerator; optimization tolerances cannot close a shard.
    nr=len(rhs);n=len(ub)
    A=coo_matrix((np.array(dd+[1]*nr,dtype=np.int64),
                  (rr+list(range(nr)),cc+[n]*nr)),shape=(nr,n+1)).tocsr()
    rhs=np.array(rhs,dtype=np.int64);ub=np.array(ub,dtype=np.int64)
    r=linprog([0]*n+[-1],A_ub=A,b_ub=rhs,bounds=[(0,int(u)) for u in ub]+[(None,None)],method="highs")
    assert r.success,r.message
    for denom in (100000,100000000):
        z=np.maximum(0,np.rint(-denom*r.ineqlin.marginals)).astype(np.int64)
        if not z.sum():continue
        residual=np.asarray(z@A).ravel()[:-1]
        num=int(z@rhs+np.maximum(0,-residual)@ub)
        if num<0:return 'dual',num
    return 'open',0

start=monotonic()
remaining5={(4,4,4),(5,4),(5,4,3),(5,4,4),(5,5),(5,5,3)}
for m in (5,6):
    C=Counter();left=defaultdict(list)
    cases=[B for B in matching(m) if m!=5 or tuple(sorted((b for _,b in B),reverse=True)) in remaining5]
    # At m=6 first test heavy matches (the empty matching is a larger LP).
    cases.sort(key=lambda B:-sum(b for i,b in B))
    for B in cases:
        if monotonic()-start>257:break
        state,num=solve(m,B)
        C[state]+=1
        if state=='open':left[tuple(sorted((b for i,b in B),reverse=True))].append([(name(i),b) for i,b in B])
    print("m",m,"tested",sum(C.values()),"/",len(cases),"certified outcomes",dict(C),
          "open by spectrum -> (count,first)",[(k,len(v),v[0]) for k,v in sorted(left.items())],
          "seconds",round(monotonic()-start,1),flush=True)
```
