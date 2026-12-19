```python
from itertools import combinations
from collections import Counter
import networkx as nx
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from time import monotonic

class Layout:
    def __init__(self, K, d):
        k, n = len(K), 23
        self.S = Solver(name="cadical195")
        self.top = 1
        self.S.add_clause([1])
        self.A = A = [[-1]*n for _ in range(n)]
        B, Z = list(range(k+1,14)), list(range(14,22))
        self.B, self.Z = B,Z
        for i,j in combinations(range(n),2):
            if j==22: a = 1 if i in Z else -1
            elif i==0 and j<14: a = 1 if j in B else -1
            elif 1<=i<j<=k: a = 1 if K.has_edge(i-1,j-1) else -1
            else: a = self.var()
            A[i][j] = A[j][i] = a
        for i in range(n):
            self.cap(A[i],8)
            if i<14: self.cap(A[i][:14],d)
        for z in Z: self.cl(A[z][:14])
        for z in Z[:d]: self.cl([-A[0][z]])
        for c in nx.connected_components(K):
            self.cl([A[u+1][v] for u in c for v in B])
        for grp in [B,Z]:
            for i,j in combinations(grp,2):
                pre = 1
                for l in range(n):
                    if l in (i,j): continue
                    a,b = A[l][i],A[l][j]
                    if a==b: continue
                    self.cl([-pre,-a,b])
                    t=self.var()
                    self.cl([-pre,-a,-b,t]);self.cl([-pre,a,b,t])
                    pre=t

        core=[*range(k+1),22]
        for free,imgs in [
            ([B[0]],[(v,) for v in B]),([Z[0]],[(v,) for v in Z]),
            (B[:2],list(combinations(B,2))),(Z[:2],list(combinations(Z,2))),
            ([B[0],Z[0]],[(v,w) for v in B for w in Z])]:
            self.templates(core,free,imgs)

        def dismant(c):
            c=set(c)
            while len(c)>1:
                N={u:({u}|set(K[u]))&c for u in c}
                x=next((x for x in c if any(x!=y and N[x]<=N[y] for y in c)),None)
                if x is None:return False
                c.remove(x)
            return True
        hard=[c for c in nx.connected_components(K) if not dismant(c)]
        assert len(hard)==1
        C=sorted(v+1 for v in hard[0])

        # Closure for one mobile cop with h and g guarding, and separately
        # two mobile cops with just g guarding. All 23 routes are available.
        E,F={},{}
        for p in range(n):
            row={r:(-1 if p==r or A[p][r]==1 else self.var()) for r in C}
            self.cl(row.values())
            for r in C:
                E[p,r]=row[r]
                self.cl([-row[r],-A[p][r]])
                F[p,r]=self.var()
                self.cl([-F[p,r],*(row[t] for t in C if r==t or A[r][t]==1)])
        for p in range(n):
            for i in range(n):
                a=1 if i==p else A[p][i]
                if a!=-1:
                    for r in C:self.cl([-E[p,r],-a,F[i,r]])
        E,F={},{}
        for p in range(n):
            for q in range(p,n):
                row=[]
                for r in range(14):
                    e=-1 if r in (p,q) or 1 in (A[p][r],A[q][r]) else self.var()
                    E[p,q,r]=E[q,p,r]=e
                    self.cl([-e,-A[p][r]]);self.cl([-e,-A[q][r]])
                    row.append(e)
                self.cl(row)
                for r in range(14):
                    opts=[row[r]]
                    for t in range(14):
                        a=A[r][t]
                        if a==-1 or row[t]==-1:continue
                        if a==1:opts.append(row[t])
                        else:
                            w=self.var()
                            self.cl([-w,a]);self.cl([-w,row[t]]);opts.append(w)
                    f=self.var()
                    F[p,q,r]=F[q,p,r]=f
                    self.cl([-f,*opts])
        for i in range(n):
            for q in range(n):
                for r in range(14):
                    m=self.var()
                    for p in range(n):
                        e=E[p,q,r]
                        a=1 if i==p else A[p][i]
                        if e!=-1 and a!=-1:self.cl([-e,-a,m])
                    for j in range(n):
                        a=1 if j==q else A[q][j]
                        if a!=-1:self.cl([-m,-a,F[i,j,r]])

    def var(self):
        self.top+=1
        return self.top

    def cl(self,ls):
        ls=set(ls)
        if 1 in ls or any(-i in ls for i in ls):return
        ls.discard(-1)
        self.S.add_clause(list(ls))

    def cap(self,row,b):
        b-=row.count(1)
        vs=[v for v in row if v>1]
        if b<0:self.cl([])
        elif b<len(vs):
            e=CardEnc.atmost(vs,b,top_id=self.top,encoding=EncType.seqcounter)
            self.top=max(self.top,e.nv)
            self.S.append_formula(e.clauses)

    def forbid(self,p):
        A=self.A
        self.cl([(-1 if j==i+1 else 1)*A[p[i]][p[j]] for i,j in combinations(range(6),2)])

    def templates(self,core,free,imgs):
        imgs=[dict(zip(free,img)) for img in imgs]
        A=self.A
        def dfs(p,left):
            if len(p)==6:
                if p[0]<p[-1] and all(v in p for v in free):
                    for im in imgs:self.forbid([im.get(u,u) for u in p])
                return
            for v in left:
                if p and (A[p[-1]][v]==-1 or any(A[u][v]==1 for u in p[:-1])):continue
                dfs(p+[v],left-{v})
        dfs([],set(core+free))

    def run(self,limit):
        st=monotonic()
        models=0
        while monotonic()-st<limit:
            self.S.conf_budget(400)
            sat=self.S.solve_limited()
            if sat is None:continue
            if not sat:return "UNSAT",models
            models+=1
            m=set(self.S.get_model())
            ns=[{v for v,a in enumerate(row) if a in m} for row in self.A]
            bad=[]
            def dfs(p,left):
                if len(p)==6:
                    if p[0]<p[-1]:bad.append(p)
                    return
                for v in left&ns[p[-1]]:dfs(p+[v],left-ns[p[-1]])
            for i in range(23):dfs([i],set(range(23))-{i})
            if not bad:return "FIXED-G SURVIVOR",[sum(1<<j for j in s) for s in ns]
            for p in bad:self.forbid(p)
        return "LIMIT",models

atlas=nx.graph_atlas_g()
ids={7:[105,128,129],6:[268,311,312,427,428,441,448,558,564,565,571,573,577,579,581,723]}
start=monotonic()
for d,ls in ids.items():
    c=Counter()
    for i in ls:
        if monotonic()-start>257:break
        t=monotonic()
        search=Layout(atlas[i],d)
        result=search.run(8)
        search.S.delete()
        c[result[0]]+=1
        print(d,i,*result,"sec",round(monotonic()-t,1),flush=True)
    print("summary",d,dict(c),flush=True)
```
