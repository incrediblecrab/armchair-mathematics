```python
import itertools as it
import time
from collections import Counter
from math import comb
from pysat.card import CardEnc, EncType
from pysat.solvers import Cadical153

# All marked graphs with e <= 191, with no restriction on the six T masks.
# Charge *each unit* of red excess, not just one per offending red cell.
# This lets the rank circuit enforce the edge ceiling without counting
# 496 edge variables. The two boundary deficit lists share the same budget.
start = time.monotonic()

def audit(n, blue):
    l, r = {}, {}
    loss = 0
    for d in range(n):
        for i in range(n-d):
            j = i+d
            if not d:
                l[i,j] = r[i,j] = 1
                continue
            x, y = r[i,j-1], l[i+1,j]
            if (i,j) in blue:
                l[i,j], r[i,j] = y, x
            else:
                l[i,j], r[i,j] = max(y,x+1), max(x,y+1)
                loss += max(0,abs(x-y)-1)
    triangles = sum((i,j) in blue and (i,h) in blue and (j,h) in blue
                    for i,j,h in it.combinations(range(n),3))
    return max(l.values()), max(r.values()), triangles

class Marked:
    def v(self):
        self.nv += 1
        return self.nv
    def add(self,*c):
        if 1 in c: return
        z = set(c)-{-1}
        if not any(-a in z for a in z): self.s.add_clause(sorted(z))
    def __init__(self,n,k,S):
        self.n,self.k,self.S=n,k,S
        self.nv=1
        self.s=Cadical153()
        self.s.add_clause([1])
        self.e={}
        for i,j in it.combinations(range(n),2):
            self.e[i,j] = self.v()
        E=self.E
        for i,j,h in it.combinations(range(n),3): self.add(-E(i,j),-E(j,h),-E(i,h))
        rv={}; charge=[]
        def Q(i,j,h,t):
            if h<=1:return 1
            if h>min(k,j-i+1):return -1
            key=i,j,h,t
            if key not in rv:rv[key]=self.v()
            return rv[key]
        for j in range(n):
            cap=min(j+1,k)
            for t,(a,b) in enumerate(((0,j),(n-1-j,n-1))):
                for h in range(2,cap+1):
                    p=Q(a,b,h,t)
                    if cap-h>=S:self.add(p)
                    else:charge.append(-p)
                if 0<j<k:
                    p=Q(a,b,j+1,t)
                    zz=[j-i//2 if i%2==0 else i//2 for i in range(j+1)]
                    if t:zz=[n-1-i for i in zz]
                    for x,y in zip(zz,zz[1:]):self.add(-p,-E(x,y))
        for d in range(1,n):
            for i in range(n-d):
                j=i+d;b=E(i,j)
                faults=[]
                for u in range(1,min(S,min(d,k)-2)+1):
                    f=self.v();charge.append(f)
                    self.add(-f,-b)
                    if faults:self.add(-f,faults[-1])
                    faults.append(f)
                for h in range(2,min(k+1,d+1)+1):
                    for t,z,carry in [
                        (0,Q(i,j-1,h-1,1),Q(i+1,j,h,0)),
                        (1,Q(i+1,j,h-1,0),Q(i,j-1,h,1))]:
                        out=Q(i,j,h,t)
                        self.add(-carry,out);self.add(-b,-out,carry)
                        self.add(b,-z,out);self.add(b,-out,z,carry)
                        self.add(-out,Q(i,j,h-1,t))
                        # Red output exceeds its "swapped input + 1" by
                        # at most the red excess. Only one output can do so.
                        for u in range(len(faults)+1):
                            v=(Q(i,j-1,h-1-u,1) if t==0 else Q(i+1,j,h-1-u,0))
                            self.add(b,-out,v,faults[u] if u<len(faults) else -1)
        if charge:
            cf=CardEnc.atmost(charge,bound=S,top_id=self.nv,encoding=EncType.seqcounter)
            self.nv=max(self.nv,cf.nv)
            for c in cf.clauses:self.s.add_clause(c)
        self.pref=[]
        self.full=[]
        for v in range(n):
            col=[];pref=[[]]
            for j in range(n):
                b=E(v,j) if v!=j else -1
                if b!=-1:
                    if len(col)==k:self.add(-b,-col[-1])
                    row=[]
                    for h in range(1,min(k,len(col)+1)+1):
                        z=col[h-1] if h<=len(col) else -1
                        y=col[h-2] if h>1 else 1
                        p=self.v();row.append(p)
                        self.add(-z,p);self.add(-b,-y,p)
                        self.add(-p,z,b);self.add(-p,z,y)
                    col=row
                pref.append(col)
            self.pref.append(pref)
            self.full.append(col[-1] if len(col)==k else -1)
        self.mark={}
        self.byfirst={}
        for i,j in it.combinations(range(n),2):
            if i+j>n-1:continue
            p=self.v();self.mark[i,j]=p
            for z in [E(i,j),self.full[i],self.full[j]]:self.add(-p,z)
            self.byfirst.setdefault(i,[]).append(p)
        self.first={}
        for i,ls in self.byfirst.items():
            f=self.v();self.first[i]=f
            self.add(-f,*ls)
            for p in ls:self.add(-p,f)
        self.add(*self.first.values())
        self.strong=set()
    def E(self,i,j):return self.e[min(i,j),max(i,j)]
    def at(self,v,p,h):
        if h<=0:return 1
        col=self.pref[v][p]
        return col[h-1] if h<=len(col) else -1
    def strengthen(self,v):
        if v in self.strong:return
        self.strong.add(v)
        n,k=self.n,self.k
        # An occ literal identifies the t-th (zero based) blue neighbor of v.
        occ=[[] for _ in range(k)]
        for y in range(n):
            if y==v:continue
            b=self.E(v,y)
            for t in range(k):
                a=self.at(v,y,t);z=self.at(v,y,t+1)
                if a==-1 or z==1:continue
                p=self.v()
                self.add(-p,a);self.add(-p,-z);self.add(-p,b);self.add(p,-a,z,-b)
                occ[t].append((y,p))
        for x in range(n):
            if x==v:continue
            bx=self.E(v,x)
            # If hit[t] is required, the unique t-th neighbor must see x
            # in blue. No AND-indicator per (x,t,y) is necessary.
            hit=[self.v() for _ in range(k)]
            for t,ls in enumerate(occ):
                for y,p in ls:
                    self.add(-hit[t],-p,self.E(x,y) if x!=y else -1)
            for g in range(k+1):
                pre=(-self.full[v],bx,-self.at(v,x,g),self.at(v,x,g+1))
                if 1 in pre:continue
                for shift in (-1,1):
                    pos={k-g,k+shift-g}-{g}
                    self.add(*pre,*(hit[j-(j>g)] for j in pos if 0<=j<=k))
    def run(self,ass,budget):
        self.s.conf_budget(budget)
        return self.s.solve_limited(assumptions=ass)
    def check(self):
        vals=set(self.s.get_model())
        blue={e for e,b in self.e.items() if b in vals}
        n,k=self.n,self.k
        l,r,t=audit(n,blue)
        need=comb(n,2)-sum(min(i,k-1) for i in range(n))
        deg=Counter(v for pair in blue for v in pair)
        mark=next(e for e in sorted(blue) if all(deg[v]==k for v in e))
        assert not t and max(l,r)<=k and need<=len(blue)<=need+self.S//2
        if n==32:
            print("original blue edges",len(blue),"mark",mark,flush=True)
            for i,j in it.combinations(range(n),2):
                if (i,j) not in blue and not any(
                    tuple(sorted((i,h))) in blue and tuple(sorted((j,h))) in blue
                    for h in range(n) if h not in (i,j)):blue.add((i,j))
            l,r,t=audit(n,blue)
            mask=sum(1<<j for j,e in enumerate(it.combinations(range(n),2)) if e in blue)
            assert not t and max(l,r)<=k
            print("COUNTEREXAMPLE maximal blue mask",hex(mask),"blue edges",len(blue),
                  "max ranks L,R",l,r,"triangles",t,"/ 4960",flush=True)

checked=Counter()
for n,k in [(4,2),(4,3),(5,2),(5,3),(6,2),(6,3),(6,4)]:
    pairs=list(it.combinations(range(n),2))
    need=comb(n,2)-sum(min(i,k-1) for i in range(n))
    possible=set()
    for e in range(need,need+3):
        for z in it.combinations(pairs,e):
            deg=Counter(v for pair in z for v in pair)
            if not any(deg[i]==deg[j]==k for i,j in z):continue
            l,r,t=audit(n,set(z))
            if not t and max(l,r)<=k:
                possible.add(e);break
    for S in (0,2,4):
        m=Marked(n,k,S)
        for v in range(n):m.strengthen(v)
        ok=m.run([],1000000)
        assert ok is any(e<=need+S//2 for e in possible),(n,k,S,possible,ok)
        if ok:m.check()
        checked[S,ok]+=1;m.s.delete()
print("exact marked small-graph checks:",sorted(checked.items()),flush=True)

m=Marked(32,13,2)
print("191-edge ceiling:",len(m.mark),"mark positions including corner edges;",m.nv,
      "variables before strengthening",flush=True)
excluded=set();hit=False
def test(ass,budget):
    global hit
    z=m.run(ass,budget)
    if z is True:
        m.check();hit=True
    return z
# Strengthen the two ends of each disjoint clique independently. First
# attempt first-endpoint groups; split unresolved groups by partner.
for i in range(32):m.strengthen(i)
print("strengthened variables/clauses",m.nv,m.s.nof_clauses(),flush=True)
for budget in (1200,6500,24000,90000):
    ct=Counter()
    for i,f in m.first.items():
        pending=[j for a,j in m.mark if a==i and (i,j) not in excluded]
        if not pending or time.monotonic()-start>247 or hit:continue
        z=test([f],budget)
        ct["group",z]+=1
        if z is False:
            m.add(-f);excluded.update((i,j) for j in pending)
            continue
        if z is True:break
        for j in pending:
            if time.monotonic()-start>247 or hit:break
            p=m.mark[i,j];ok=test([p],max(120,budget//5))
            ct["pair",ok]+=1
            if ok is False:m.add(-p);excluded.add((i,j))
    print("budget",budget,"outcomes",sorted((str(k),v) for k,v in ct.items()),
          "excluded",len(excluded),"/",len(m.mark),"elapsed",round(time.monotonic()-start,1),flush=True)
    if hit or len(excluded)==len(m.mark) or time.monotonic()-start>247:break
print("unresolved partner positions by first endpoint:",
      {i:[j for a,j in m.mark if a==i and (i,j) not in excluded]
       for i in m.first if any((a,j) not in excluded for a,j in m.mark if a==i)},
      "hit",hit,flush=True)
m.s.delete()
```
