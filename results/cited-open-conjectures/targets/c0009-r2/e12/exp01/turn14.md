```python
from collections import Counter
from hashlib import sha256
from itertools import combinations, product
from time import monotonic
from pysat.card import CardEnc, EncType, ITotalizer
from pysat.solvers import Solver

# Seven-vertex remainder: finish the unordered catalog at 192 edges,
# then descend to 191. Record exact canonical weighted quotients rather
# than counting solver models as graphs.
start = monotonic()

def skeletons(m):
    for n0,n1 in product(range(1,12),range(1,13)):
        for n2,n3,n4 in product(range(1,13-n0),range(1,8),range(1,14-n1)):
            n=(n0,n1,n2,n3,n4)
            if any(n[i]+n[(i+2)%5]>13 for i in range(5)): continue
            h=32-sum(n)
            for z in range(8-n3):
                S=64-h-z
                if 3*(61-S)>397-2*m: continue
                q=7-n3-z
                for s2 in range(q+1):
                    for s3 in range(q-s2+1):
                        s=(13-n1-n4,12-n0-n2,s2,s3,q-s2-s3)
                        d=tuple(s[i]+n[(i-1)%5]+n[(i+1)%5] for i in range(5))
                        if max(d)>13 or any(d[i]==d[(i+1)%5]==13 for i in range(5)): continue
                        if any((tuple(d[(i+u*j)%5] for j in range(5)),
                                tuple(n[(i+u*j)%5] for j in range(5)))<(d,n)
                               for i in range(5) for u in (-1,1)
                               if d[i]==13 and d[(i+u)%5]==12): continue
                        a=(-1,)*z+tuple(i for i in range(5) for _ in range(s[i]))
                        assert len(a)==h and sum(d)==S
                        b=[]
                        for t in a:
                            adj=sum(n[i]-1 for i in range(5) if t<0 or (i-t)%5 not in (1,4))
                            adj+=(t>=0)+h-(s[t] if t>=0 else 1)
                            b.append(min(adj,12 if t>=0 and d[t]==13 else 13))
                        caps=[d[i] for i in range(5) for _ in range(n[i])]+b
                        kmax=min(13,caps.count(13))
                        if sum(caps)-caps.count(13)+kmax<2*m: continue
                        paths=max(3,n3+max(s[2],s[4])-1)
                        if paths*(61-S)>384+kmax-2*m: continue
                        yield d,n,a,tuple(b)

class CNF:
    def __init__(self):
        self.cl=[[1]]; self.top=1; self.cache={}
    def var(self):
        self.top+=1
        return self.top
    def add(self,*l):
        if 1 in l:return
        q=set(l);q.discard(-1)
        if not any(-v in q for v in q):self.cl.append(sorted(q))
    def both(self,x,y):
        if x==-1 or y==-1 or x==-y:return -1
        if x==1 or x==y:return y
        if y==1:return x
        k=(x,y) if x<y else (y,x)
        v=self.cache.get(k)
        if v is None:
            v=self.var();self.cache[k]=v
            self.cl.extend(([-v,x],[-v,y],[v,-x,-y]))
        return v
    def atmost(self,l,k):
        k-=l.count(1); l=[v for v in l if abs(v)>1]
        if k<0:self.cl.append([])
        elif k==0:self.cl.extend([-v] for v in l)
        elif k<len(l):
            enc=CardEnc.atmost(l,k,top_id=self.top,encoding=EncType.seqcounter)
            self.top=max(self.top,enc.nv);self.cl.extend(enc.clauses)
    def lex(self,A,B):
        p=1
        for x,y in zip(A,B):
            if x!=y:
                self.add(-p,-x,y)
                p=self.both(self.both(p,-self.both(x,-y)),-self.both(-x,y))

def build(sk,m):
    d,n,a,b=sk;c=CNF()
    E=[[-1]*32 for _ in range(32)]; cls=[]; gr=[]; rep=set(); bits=[]
    def edge(x,y,v):E[x][y]=E[y][x]=v
    for i,ni in enumerate(n):
        k=len(cls);gr.append(list(range(k,k+ni)));rep.add(k);cls += [i]*ni
    base=len(cls);ex=range(base,32)
    for x,y in combinations(ex,2):
        if a[x-base]<0 or a[x-base]!=a[y-base]:
            v=c.var();bits.append(v);edge(x,y,v)
    for x,k in enumerate(cls):
        for y,t in zip(ex,a):
            if x in rep:v=1 if t==k else -1
            elif t>=0 and (t-k)%5 in (1,4):v=-1
            else:v=c.var();bits.append(v)
            edge(x,y,v)
    for k in range(5):
        for x in gr[k]:
            for y in gr[(k+1)%5]:
                common=[c.both(E[x][j],E[y][j]) for j in ex
                        if E[x][j]!=-1 and E[y][j]!=-1]
                if not common:edge(x,y,1);continue
                if 1 in common:continue
                v=c.var();edge(x,y,v);c.add(v,*common)
                for t in common:c.add(-t,-v)
    for y in ex:
        for x in range(y):
            for z in range(y+1,32):c.add(-E[x][y],-E[x][z],-E[y][z])
            if E[x][y]!=1 and not any(u==v==1 for u,v in zip(E[x],E[y])):
                c.add(E[x][y],*(c.both(u,v) for u,v in zip(E[x],E[y]) if u!=-1 and v!=-1))
    for g in gr:
        for i,j in zip(g[1:],g[2:]):c.lex(E[i][base:],E[j][base:])
    for i in range(base,31):
        if a[i-base]==a[i+1-base]:c.lex(E[i][:base],E[i+1][:base])
    # Some independent sets are free to check before solving. For each
    # pair of nonconsecutive normal classes, its entire union is red.
    # A red clique of t exceptions may not have more than 13-t common
    # nonneighbors in that union. Apply t=1,2 where this is nontrivial.
    for i in range(5):
        g=gr[i]+gr[(i+2)%5]
        if len(g)>=12:
            for x in ex:
                if len(g)==13:c.add(*(E[x][y] for y in g))
                for z in range(x+1,32):
                    if E[x][z]==1:continue
                    if len(g)==12:
                        c.add(E[x][z],*(E[t][y] for t in (x,z) for y in g))
                    elif len(g)==13:
                        for omit in range(len(g)):
                            c.add(E[x][z],*(E[t][y] for t in (x,z)
                                            for j,y in enumerate(g) if j!=omit))
    caps=[min(k,32-row.count(-1)) for k,row in zip([d[k] for k in cls]+list(b),E)]
    budget=sum(caps)-2*m
    if budget<0:c.add();return c,E,bits
    hi=[-1 if k<13 else 1 if i in rep else c.var() for i,k in enumerate(caps)]
    c.atmost(hi,13)
    for i,j in combinations(range(32),2):
        if hi[i]!=-1 and hi[j]!=-1 and E[i][j]!=-1:c.add(-hi[i],-hi[j],-E[i][j])
    slack=[]
    for i,(k,row) in enumerate(zip(caps,E)):
        c.atmost(row+([-hi[i]] if k==13 else []),k)
        vs=[v for v in row if abs(v)>1]
        skip=row.count(1)+len(vs)-k
        assert skip>=0
        if skip<len(vs):
            with ITotalizer(lits=[-v for v in vs],ubound=min(len(vs)-1,skip+budget),
                            top_id=c.top) as t:
                c.top=max(c.top,t.top_id);c.cl.extend(t.cnf.clauses)
                slack.extend(t.rhs[skip:])
                if skip+budget<len(t.rhs):c.add(-t.rhs[skip+budget])
    c.atmost(slack,budget)
    return c,E,bits

def indices(s):
    while s:
        b=s&-s;s-=b
        yield b.bit_length()-1

def quotient(B):
    weights=Counter(B)
    rows=list(weights)
    reps=[B.index(r) for r in rows]
    adj=tuple(sum(((r>>v)&1)<<i for i,v in enumerate(reps)) for r in rows)
    return tuple(weights.values()),adj,reps

def ind14(w,adj):
    # It suffices to search the weighted twin quotient for a red clique.
    def rec(s,k,mask):
        if k<=0:return mask
        total=sum(w[i] for i in indices(s))
        while total>=k:
            b=s&-s;s-=b;i=b.bit_length()-1
            z=rec(s&~adj[i],k-w[i],mask|b)
            if z:return z
            total-=w[i]
        return 0
    return rec((1<<len(w))-1,14,0)

def canonical(w,adj):
    groups={}
    for i,wi in enumerate(w):
        groups.setdefault((wi,adj[i].bit_count()),[]).append(i)
    def search(part):
        while True:
            masks=[sum(1<<j for j in cell) for cell in part]
            out=[]
            for cell in part:
                if len(cell)==1:out.append(cell);continue
                blocks={}
                for i in cell:
                    key=tuple((adj[i]&a).bit_count() for a in masks)
                    blocks.setdefault(key,[]).append(i)
                out.extend(blocks[k] for k in sorted(blocks))
            if len(part)==len(out):break
            part=out
        choices=[(len(v),j) for j,v in enumerate(part) if len(v)>1]
        if not choices:
            p=[cell[0] for cell in part]
            edge=sum(((adj[y]>>x)&1)<<b for b,(x,y) in enumerate(combinations(p,2)))
            return tuple(w[i] for i in p),edge
        _,j=min(choices);cell=part[j]
        return min(search(part[:j]+[[i],[t for t in cell if t!=i]]+part[j+1:]) for i in cell)
    return search([groups[k] for k in sorted(groups)])

for threshold in (192,191):
    P=sorted(skeletons(threshold),key=lambda p:(-sum(p[0]),p))
    print("seven-case e >=",threshold,"skeletons by maximal pentagon sum",
          sorted(Counter(sum(d) for d,n,a,b in P).items(),reverse=True),flush=True)
    cats={}; models=Counter(); finished=Counter(); interrupted=None
    for ix,sk in enumerate(P):
        if monotonic()-start>=260:break
        S=sum(sk[0])
        c,E,bits=build(sk,threshold)
        with Solver(name='cadical195',bootstrap_with=c.cl) as sol:
            while monotonic()-start<261:
                sol.conf_budget(30000)
                sat=sol.solve_limited()
                if sat is None:continue
                if not sat:
                    finished[S]+=1
                    break
                truth=set(sol.get_model())
                B=tuple(sum(1<<j for j,v in enumerate(row) if v in truth) for row in E)
                w,adj,reps=quotient(B)
                e=sum(w[i]*sum(w[j] for j in indices(adj[i])) for i in range(len(w)))//2
                assert threshold<=e<=198 and sum(w)==32
                bad=ind14(w,adj)
                if bad:
                    tw={B[reps[i]] for i in indices(bad)}
                    I=[i for i,r in enumerate(B) if r in tw][:14]
                    assert len(I)==14
                    sol.add_clause([E[x][y] for x,y in combinations(I,2)])
                    continue
                models[e]+=1
                K=canonical(w,adj)
                cat=cats.setdefault(e,set())
                if K not in cat:
                    deg=[r.bit_count() for r in B]
                    assert max(deg)==13 and all(
                        (not(B[i]&B[j]) and min(deg[i],deg[j])<13)
                        if B[i]>>j&1 else B[i]&B[j]
                        for i,j in combinations(range(32),2))
                    cat.add(K)
                sol.add_clause([-v if v in truth else v for v in bits])
            else:interrupted=(ix,sk)
        if (ix+1)%300==0:
            print("skeletons visited",ix+1,"distinct",{k:len(v) for k,v in cats.items()},
                  "elapsed",round(monotonic()-start,1),flush=True)
    completed=sum(finished.values())==len(P)
    print("threshold",threshold,"STRUCTURALLY EXHAUSTED" if completed else "PARTIAL",
          "finished by sum",sorted(finished.items(),reverse=True),
          "unfinished",len(P)-sum(finished.values()),"interrupted",interrupted,
          "valid models",dict(models),flush=True)
    for e,cat in sorted(cats.items(),reverse=True):
        lines=[" ".join(map(str,w))+":"+format(mask,"x")+"\n" for w,mask in sorted(cat)]
        print("blue edges",e,"nonisomorphic graphs",len(cat),"quotient sizes",
              sorted(Counter(len(w) for w,mask in cat).items()),
              "catalog sha256",sha256("".join(lines).encode()).hexdigest(),flush=True)
    if completed:
        assert all(len(cats.get(e,()))==v for e,v in [(195,9),(194,124),(193,317)])
    if not completed or monotonic()-start>=254:break
print("Catalogs are unordered; this run makes no new order exclusions.")
```
