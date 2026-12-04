```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from threading import Timer
from time import monotonic
from hashlib import sha256
from pysat.solvers import Glucose4, Minisat22

start = monotonic()

# Test clique uniqueness independently, on every merger of two blue
# K7s sharing their fourth vertex. Letters 1,2,3 mean membership in
# the first clique, the second clique, or both. Unspecified edges are red.
@lru_cache(None)
def merges(a,b):
    if a==b==0: return [()]
    out=[]
    for x,da,db in ((1,1,0),(2,0,1),(3,1,1)):
        if a>=da and b>=db:
            out.extend((x,)+s for s in merges(a-da,b-db))
    return out

def ap_count_matrix(A):
    return sum(A[a][h] and A[b][h] and A[b][g] and A[c][g] and
               A[c][f] and A[d][f] and A[d][e]
               for a,b,c,d,e,f,g,h in combinations(range(len(A)),8))

survivors=[]
tested=0
for left in merges(3,3):
    for right in merges(3,3):
        w=left+(3,)+right
        A=[[bool(a&b) for b in w] for a in w]
        if ap_count_matrix(A)==0: survivors.append(w)
        tested+=1
print("two K7s sharing their fourth vertex: tested",tested,
      "AP8-free mergers",survivors,flush=True)
assert survivors==[(3,)*7]

class F:
    def __init__(self):
        self.n=1
        self.C=[[1]]
        self.cache={}
    def new(self):
        self.n+=1
        return self.n
    def add(self,*xs):
        if 1 not in xs:
            self.C.append([x for x in xs if x!=-1])
    def AND(self,a,b):
        if -1 in (a,b) or a==-b: return -1
        if a==1: return b
        if b==1 or a==b: return a
        key=(min(a,b),max(a,b))
        if key not in self.cache:
            z=self.cache[key]=self.new()
            self.add(-z,a); self.add(-z,b); self.add(z,-a,-b)
        return self.cache[key]
    def OR(self,a,b): return -self.AND(-a,-b)
    def scan(self,xs,k,cap=False):
        rows=[[1]+[-1]*k]
        for x in xs:
            p=rows[-1]
            if cap: self.add(-p[k],-x)
            q=[1]
            for a,b in zip(p[1:],p):
                if a==-1 or b==1: z=self.OR(a,self.AND(x,b))
                else:
                    z=self.new()
                    self.add(-a,z); self.add(-x,-b,z)
                    self.add(-z,a,x); self.add(-z,a,b)
                q.append(z)
            rows.append(q)
        return rows
    def exact(self,xs,k):
        if k==0:
            for x in xs:self.add(-x)
        else:
            self.add(self.scan(xs,k,True)[-1][k])

def build(n,m):
    f=F()
    V=range(n)
    pairs=list(combinations(V,2))
    B={e:f.new() for e in pairs}
    def b(x,y):return B[min(x,y),max(x,y)]
    H={};O={}
    for x,y in pairs:
        h=f.new()
        H[x,y],H[y,x]=h,-h
        O[x,y]=f.AND(-b(x,y),h)
        O[y,x]=f.AND(-b(x,y),-h)
    for x,y,z in combinations(V,3):
        for a,c,d in ((x,y,z),(y,z,x),(z,x,y)):
            f.add(-H[c,a],b(c,d),b(d,a))
    for a,c,d,e in combinations(V,4):
        f.add(b(a,c),b(c,d),b(d,e),b(a,e))

    prev={(i,j):1 for i in V for j in range(i,n)}
    for s in range(2,9):
        cur={}
        for width in range(s-1,n):
            for i in range(n-width):
                j=i+width
                skip,tail=(((i,j-1),(i+1,j)) if s%2==0 else
                           ((i+1,j),(i,j-1)))
                z=-1 if s==8 else f.new()
                cur[i,j]=z
                f.add(-cur.get(skip,-1),z)
                f.add(-b(i,j),-prev[tail],z)
        prev=cur

    picked=[]
    for inside in (False,True):
        p=B; slots=[]; rounds=[]
        for t in range(6):
            q={}; pick={}
            rows=(t%2==0) if inside else (t%2==1)
            for v in V:
                line=([(v,w) for w in V if (v,w) in p] if rows else
                      [(w,v) for w in V if (w,v) in p])
                if not line: continue
                if (rows and not inside) or (not rows and inside): line.reverse()
                seen=-1
                for i,e in enumerate(line):
                    pick[e]=f.AND(p[e],-seen)
                    if i:q[e]=f.AND(p[e],seen)
                    seen=f.OR(seen,p[e])
                slots.append(-seen)
            rounds.append(pick)
            p=q
        for z in p.values():f.add(-z)
        f.exact(slots,6*n-21-m)
        picked.append(rounds)
    # In a blue K7, its six zigzag edges are picked in order by
    # outer peeling, and in reverse order by inner peeling. Indeed
    # they survive the requisite rounds within the K7 itself. If one
    # survived an extra round, the extra extension on that side and
    # the remaining clique vertices on the other side would give AP8.
    eligible=[{e:f.AND(picked[0][t].get(e,-1),picked[1][5-t].get(e,-1))
               for e in pairs} for t in range(6)]

    delta=m-(n*(n-1)//2-7*n)
    full={}; deficits=[[],[]]
    for v in V:
        cyc=[(v+t)%n for t in range(1,n)]
        I=f.scan([O[w,v] for w in cyc],7,True)
        A=f.scan([O[v,w] for w in cyc[::-1]],7,True)[::-1]
        for i in range(n):
            for j in range(1,8):f.add(-I[i][j],-A[i][8-j])
        for s,row in enumerate((I[-1],A[0])):
            deficits[s].extend(-z for z in row[1:])
            full[v,s]=row[7]
    for ds in deficits:f.exact(ds,delta)

    # Every full directional class belongs to the catalogue indexed
    # by its median h. Catalogue entries with no owner may be inactive.
    centres=range(3,n-3)
    owner={}
    for v in V:
        for s in (0,1):
            opts=[]
            for h in centres:
                if h==v:continue
                z=owner[v,s,h]=f.new(); opts.append(z)
                f.add(-z,full[v,s])
                f.add(-z,O[v,h] if s else O[h,v])
            f.add(-full[v,s],*opts)
            f.scan(opts,1,True)

    for h in centres:
        use=f.new()
        M=[f.new() if w!=h else use for w in V]
        f.add(-use,*(z for (v,s,k),z in owner.items() if k==h))
        ranks=[{} for _ in range(7)]
        ranks[3][h]=use
        for block,offset in ((range(h),0),(range(h+1,n),4)):
            ct=f.scan([M[w] for w in block],3,True)
            f.add(-use,ct[-1][3])
            for i,w in enumerate(block):
                f.add(-M[w],use)
                for k in range(3):
                    if i<k or len(block)-i<3-k:continue
                    ranks[offset+k][w]=f.AND(M[w],f.AND(ct[i][k],-ct[i][k+1]))
        for x,y in pairs:f.add(-M[x],-M[y],b(x,y))
        path=(0,6,1,5,2,4,3)
        for t,(a,c) in enumerate(zip(path,path[1:])):
            E=eligible[t]
            for x,z in ranks[a].items():
                support=[]
                for y,wbit in ranks[c].items():
                    if (y-x)*(c-a)<=0 or abs(y-x)<abs(c-a):continue
                    support.append(f.AND(wbit,E[min(x,y),max(x,y)]))
                f.add(-z,*support)
            for y,z in ranks[c].items():
                support=[]
                for x,wbit in ranks[a].items():
                    if (y-x)*(c-a)<=0 or abs(y-x)<abs(c-a):continue
                    support.append(f.AND(wbit,E[min(x,y),max(x,y)]))
                f.add(-z,*support)
        cyc=[(h+t)%n for t in range(1,n)]
        seen=passed=-1
        for v in cyc:
            inc,out=(owner[v,s,h] for s in (0,1))
            who=f.OR(inc,out)
            f.add(-who,use);f.add(-who,-M[v]);f.add(-who,-passed)
            passed=f.OR(passed,f.AND(seen,M[v]))
            seen=f.OR(seen,who)
            for s,z in ((0,inc),(1,out)):
                for w in V:
                    if w==v:continue
                    o=O[v,w] if s else O[w,v]
                    f.add(-z,-M[w],o);f.add(-z,M[w],-o)
        # All owners lie in one cyclic gap of their common clique:
        # alternating two owners and two members would give a red MC4.
        # A red edge between two owners forces their red triangles
        # with h to be oriented clockwise.
        for i,v in enumerate(cyc):
            for w in cyc[i+1:]:
                for a,c in ((0,0),(1,1),(1,0)):
                    f.add(-owner[v,a,h],-owner[w,c,h],b(v,w))
    return f,B

def recount(n,bits):
    V=range(n)
    red={e for e,x in zip(combinations(V,2),bits,strict=True) if x=="1"}
    mc=sum((a,b) in red and (b,c) in red and (c,d) in red and (a,d) in red
           for a,b,c,d in combinations(V,4))
    ap=sum((a,h) not in red and (b,h) not in red and (b,g) not in red
           and (c,g) not in red and (c,f) not in red and (d,f) not in red
           and (d,e) not in red for a,b,c,d,e,f,g,h in combinations(V,8))
    return n*(n-1)//2-len(red),mc,ap

def run(n,m,seconds,fixed=None):
    f,B=build(n,m)
    if fixed is not None:
        for z,x in zip(B.values(),fixed,strict=True):f.add(z if x=="0" else -z)
    with Glucose4(bootstrap_with=f.C,with_proof=True) as s:
        timer=Timer(seconds,s.interrupt)
        timer.start()
        t=monotonic()
        try:ans=s.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
        print("n",n,"blue",m,"vars",f.n,"clauses",len(f.C),"result",ans,
              "conflicts",s.accum_stats()["conflicts"],"seconds",round(monotonic()-t,2),
              flush=True)
        if ans is True:
            pos=set(s.get_model())
            bits="".join("0" if z in pos else "1" for z in B.values())
            counts=recount(n,bits)
            print("lex red bits",bits,"independent (blue,MC4,AP8)",counts,flush=True)
            assert counts==(m,0,0)
        elif ans is False:
            proof=s.get_proof() or []
            h=sha256()
            for l in proof:h.update((l+"\n").encode())
            print("proof lines",len(proof),"sha256",h.hexdigest(),flush=True)
            deadline=min(start+284,monotonic()+33)
            with Minisat22(bootstrap_with=f.C) as verifier:
                checked=0
                for l in proof+["0"]:
                    if l.startswith("d "):continue
                    if checked%256==0 and monotonic()>deadline:
                        print("RUP check incomplete after",checked,flush=True)
                        break
                    xs=list(map(int,l.split()))
                    assert xs and xs.pop()==0
                    ok,_=verifier.propagate(assumptions=[-x for x in xs])
                    if ok:
                        print("non-RUP addition",checked+1,flush=True)
                        break
                    checked+=1
                    if not xs:
                        print("blue",m,"RUP VERIFIED",checked,"additions",flush=True)
                        break
                    verifier.add_clause(xs)
        return ans

hx="009ffe0dff487ffa402ffcfff489bffffe9007f1afe01fb5fe5fc0b02c3d167cb0000"
assert run(24,121,8,"".join(f"{int(x,16):04b}" for x in hx)) is True
for i,m in enumerate((129,127,128)):
    budget=max(2,min(76,(275-(monotonic()-start))/(3-i)-5))
    if run(25,m,budget) is True:break
```
