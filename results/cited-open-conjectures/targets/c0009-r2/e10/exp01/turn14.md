```python
import itertools as it
import time
from collections import Counter
from math import comb

from pysat.card import CardEnc, EncType
from pysat.solvers import Cadical153

# At exactly 190 blue edges the rank budget is tight. Test this slice
# directly on ordered edges, without any restriction on T or twin types.
# A marked pair is required, but maximality need not be imposed: UNSAT
# also excludes the maximal graphs, and a SAT witness can be saturated.
start = time.monotonic()

def audit(n, blue):
    L, R = {}, {}
    for d in range(n):
        for i in range(n-d):
            j = i+d
            if not d:
                L[i,j] = R[i,j] = 1
            else:
                x, y = R[i,j-1], L[i+1,j]
                L[i,j], R[i,j] = ((y,x) if (i,j) in blue else
                                   (max(y,x+1),max(x,y+1)))
    deg = Counter(v for e in blue for v in e)
    tri = sum((i,j) in blue and (i,k) in blue and (j,k) in blue
              for i,j,k in it.combinations(range(n),3))
    return max(L.values()),max(R.values()),tri,deg

class ExactSlice:
    def __init__(self,n,k,mark=True):
        self.n,self.k=n,k
        self.s=Cadical153()
        self.nv=1
        self.s.add_clause([1])
        self.e={}
        for i,j in it.combinations(range(n),2):
            self.e[i,j] = -1 if min(i+j,2*n-2-i-j)<=k-1 else self.v()
        def E(i,j):return self.e[tuple(sorted((i,j)))]
        for i,j,h in it.combinations(range(n),3):
            self.add(-E(i,j),-E(j,h),-E(i,h))
        self.rank={}
        def Q(i,j,h,t):
            if h<=1:return 1
            if h>min(k,j-i+1):return -1
            if (t==0 and i==0) or (t==1 and j==n-1):return 1
            key=(i,j,h,t)
            if key not in self.rank:self.rank[key]=self.v()
            return self.rank[key]
        for gap in range(1,n):
            for i in range(n-gap):
                j=i+gap;b=E(i,j)
                for h in range(2,min(k+1,gap+1)+1):
                    for t,z,carry in [
                        (0,Q(i,j-1,h-1,1),Q(i+1,j,h,0)),
                        (1,Q(i+1,j,h-1,0),Q(i,j-1,h,1))]:
                        out=Q(i,j,h,t)
                        self.add(-carry,out)
                        self.add(-b,-out,carry)
                        self.add(b,-z,out)
                        self.add(b,z,-out)
                        self.add(-out,Q(i,j,h-1,t))
        # Prefix/suffix neighbor counters. If j is a blue neighbor of v,
        # its high-start rank on [0,j] is >= the number of v-neighbors
        # there; more usefully the rank starting at ANY neighbor i inside
        # [i,j] is >= the interval's neighborhood count. At a marked
        # vertex, no blue neighbor can be separated from its antipodal
        # partner in the sorted neighborhood + an outsider by two red
        # incident traversal edges. Encode these latter implications lazily.
        self.pref=[]
        self.full=[]
        for i in range(n):
            col=[]
            prefix=[[]]
            for j in range(n):
                b=E(i,j) if i!=j else -1
                if b!=-1:
                    if len(col)>=k:self.add(-b,-col[k-1])
                    nc=[]
                    for t in range(1,min(k,len(col)+1)+1):
                        z=col[t-1] if t<=len(col) else -1
                        y=col[t-2] if t>=2 else 1
                        p=self.v()
                        self.add(-z,p);self.add(-b,-y,p)
                        self.add(-p,z,b);self.add(-p,z,y)
                        nc.append(p)
                    col=nc
                prefix.append(col)
            self.pref.append(prefix)
            self.full.append(col[k-1] if len(col)>=k else -1)
        self.marks={}
        if mark:
            for (i,j),b in self.e.items():
                if b==-1 or i+j>n-1:continue # choose orientation by reflection
                t=self.v();self.marks[i,j]=t
                for a in (b,self.full[i],self.full[j]):self.add(-t,a)
            self.add(*self.marks.values())
        self.lex=[]
    def v(self):
        self.nv+=1
        return self.nv
    def add(self,*lits):
        if 1 in lits:return
        z=set(lits)-{-1}
        if not any(-a in z for a in z):self.s.add_clause(sorted(z))
    def at(self,v,p,h):
        if h<=0:return 1
        col=self.pref[v][p]
        return col[h-1] if h<=len(col) else -1
    def strengthen(self,vertices):
        # For an outside vertex x in gap g of N(v), and a neighbor y at
        # index t in N(v), the position of y in N(v)+x is t+[y>x].
        # For the two traversals, red incident edges of x have endpoint
        # rank sums k or k+1, and k or k-1 respectively. If the required
        # one or two edges are red, that traversal uses all k+1 vertices.
        # Encode "y is the t-th blue neighbor" by a single indicator,
        # then OR the appropriate blue-to-x indicators for each traversal.
        n,k=self.n,self.k
        for v in vertices:
            if self.full[v]==-1:continue
            occ={}
            for y in range(n):
                if y==v:continue
                b=self.e[tuple(sorted((v,y)))]
                if b==-1:continue
                for t in range(k):
                    a=self.at(v,y,t);z=self.at(v,y,t+1)
                    if a==-1 or z==1:continue
                    f=self.v();occ[t,y]=f
                    self.add(-f,b);self.add(-f,a);self.add(-f,-z)
                    self.add(f,-b,-a,z)
            for x in range(n):
                if x==v:continue
                bx=self.e[tuple(sorted((v,x)))]
                touch={}
                for (t,y),f in occ.items():
                    if y==x:continue
                    xy=self.e[tuple(sorted((x,y)))]
                    if xy==-1:continue
                    p=self.v()
                    # Only the forward implication is needed; whenever
                    # the edge and occurrence hold, the indicator MAY be set.
                    self.add(-p,f);self.add(-p,xy)
                    touch.setdefault(t+(y>x),[]).append(p)
                for g in range(k+1):
                    pre=(-self.full[v],bx,-self.at(v,x,g),self.at(v,x,g+1))
                    if 1 in pre:continue
                    for shift in (-1,1):
                        pos={k-g,k+shift-g}-{g}
                        self.add(*pre,*(p for j in pos for p in touch.get(j,[])))
    def trial(self,ass,budget):
        self.s.conf_budget(budget)
        return self.s.solve_limited(assumptions=ass)
    def audit_model(self):
        val=set(self.s.get_model())
        blue={e for e,b in self.e.items() if b in val}
        n,k=self.n,self.k
        l,r,t,deg=audit(n,blue)
        need=comb(n,2)-sum(min(i,k-1) for i in range(n))
        assert len(blue)==need and l<=k and r<=k and t==0
        if self.marks:
            assert any(deg[i]==deg[j]==k for i,j in blue)
        if n==32:
            # Add any available blue edges; the original marked endpoints
            # retain degree 13 since red avoidance bounds every blue degree.
            for i,j in it.combinations(range(n),2):
                if (i,j) in blue:continue
                if not any(tuple(sorted((i,h))) in blue and tuple(sorted((j,h))) in blue
                           for h in range(n) if h not in (i,j)):
                    blue.add((i,j))
            l,r,t,deg=audit(n,blue)
            mark=next((i,j) for i,j in sorted(blue) if deg[i]==deg[j]==k)
            mask=sum(1<<z for z,e in enumerate(it.combinations(range(n),2)) if e in blue)
            assert max(l,r)<=13 and t==0
            print("COUNTEREXAMPLE after saturation: blue mask",hex(mask),"blue edges",len(blue),
                  "both red ranks",l,r,"triangles",t,"/ 4960","marked edge",mark,flush=True)

# Compare the entire zero-slack search with unstructured enumeration,
# including the optional degree mark and the neighborhood strengthening.
checks=Counter()
for n,k in [(4,2),(4,3),(5,2),(5,3),(5,4),(6,2),(6,3),(6,4)]:
    pairs=list(it.combinations(range(n),2))
    need=comb(n,2)-sum(min(i,k-1) for i in range(n))
    valid=[False,False]
    for es in it.combinations(pairs,need):
        l,r,t,d=audit(n,set(es))
        if max(l,r)<=k and not t:
            valid[0]=True
            if any(d[i]==d[j]==k for i,j in es):valid[1]=True
    for mark in (False,True):
        m=ExactSlice(n,k,mark)
        m.strengthen(range(n))
        ok=m.trial([],1000000)
        assert ok is valid[mark],(n,k,mark,valid,ok)
        if ok:m.audit_model()
        checks[mark,ok]+=1;m.s.delete()
print("complete small marked/unmarked checks",sorted(checks.items()),flush=True)

m=ExactSlice(32,13)
print("zero-slack model (arbitrary T):",len(m.marks),"marked positions modulo reversal;",
      m.nv,"variables",m.s.nof_clauses(),"clauses",flush=True)
st=m.trial([],120000)
print("unrestricted mark selector result",st,"elapsed",round(time.monotonic()-start,1),flush=True)
if st is True:m.audit_model()
elif st is None:
    excluded=set();groups={}
    for i,j in m.marks:groups.setdefault(i,[]).append(j)
    # First exhaust individual mark locations for a fixed order endpoint.
    # This proves a useful subcase even if the global instance times out.
    for i,js in sorted(groups.items()):
        if time.monotonic()-start>242:break
        m.strengthen([i])
        pending=list(js)
        for budget in (800,6000,40000,150000):
            nextpass=[]
            for j in pending:
                if time.monotonic()-start>250:break
                res=m.trial([m.marks[i,j]],budget)
                if res is True:
                    m.audit_model();st=True;break
                if res is False:
                    excluded.add((i,j));m.add(-m.marks[i,j])
                else:nextpass.append(j)
            pending=nextpass
            if st is True or not pending or time.monotonic()-start>250:break
        print("smaller marked position",i,"excluded partners",
              sorted(j for j in js if (i,j) in excluded),"of",js,
              "elapsed",round(time.monotonic()-start,1),flush=True)
        if st is True:break
    print("exactly excluded marked positions",len(excluded),"/",len(m.marks),
          "unresolved",len(m.marks)-len(excluded),"hit",st is True,flush=True)
m.s.delete()
```
