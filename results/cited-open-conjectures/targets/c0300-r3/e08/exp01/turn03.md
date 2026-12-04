```python
import base64, itertools as it, json, zlib, shutil, importlib.util
from collections import Counter
from fractions import Fraction as F
import networkx as nx
import numpy as np
from scipy.optimize import linprog

print("generators", {s:shutil.which(s) for s in ("plantri","geng","nauty-geng","planarg","fullgen","g++")})
print("modules", {s:bool(importlib.util.find_spec(s)) for s in ("pynauty","igraph","planarity","pygraphviz","highspy")})
data = """c-p;G!A`?44E>cUXD$qc5SM4iAcHDoq#brZQ`o5-kPv6YzhkFjjM5EQH>xyo?D+ZhCFyHAPZyK>q)!iIZCV^n((zgK*rRB31tVgAh%hr=CXd_8ZAN2I0wcqFL;e!DTMq=}^t3|G9a4p$c%}k_zzQ?eM{jPRa5ym|pyj}vS6-;aIQxo>3hf^F!sy)-*0m40pMuO|Q{?BA9x?fS71>rLlslPL<;qIALXlC>z$J9cn-!>n!xF?Au5Z}ks}s-AZblXrT4+!zACyoop)3)-0oJtgZ;N!Vw_+Dyoe_Z=>1H+7e8+{*fpCZT@@U*49Rh6mkGL{Y-~Hfj;Y$a?-ON{a(Raf+lRfU6{6UAIUt|xL2G6e?<i6SHd;F<`?aa68E2H&YyuAZYg2kr"""
cat = json.loads(zlib.decompress(base64.b85decode(data)))
p = F(3,8)

def analyze(G):
    n=len(G)
    assert min(dict(G.degree()).values())>=2
    ports=sorted(u for u in G if G.degree(u)==2)
    assert all(nx.shortest_path_length(G,u,v)!=2 for u,v in it.combinations(ports,2))
    cl=list(nx.find_cliques(nx.complement(G)))
    k=max(map(len,cl))
    assert 8*k==3*n
    S=[sum(1<<v for v in s) for s in cl if len(s)==k]
    M=np.array(S,np.int64)
    eq=np.vstack([np.ones(len(S),int)]+[((M>>v)&1) for v in range(n)])
    rhs=[F(1)]+[p]*n
    subsets={d:[T for T in it.combinations(ports,d)
                if not any(G.has_edge(x,y) for x,y in it.combinations(T,2))]
             for d in (1,2,3)}
    components=[]
    shapes=[(T,) for d in (2,3) for T in subsets[d]]
    sides=subsets[1]+subsets[2]
    shapes.extend((T,U) for T,U in it.combinations(sides,2) if not set(T)&set(U))
    def add(H,c):
        h=len(H); H.add_nodes_from(range(h,h+len(c)))
        H.add_edges_from((h+j,u) for j,T in enumerate(c) for u in T)
        if len(c)==2: H.add_edge(h,h+1)
    constraints={}
    def row(T):
        b=sum(1<<u for u in T)
        return (M&b)==0
    for c in shapes:
        H=G.copy(); add(H,c)
        if not nx.check_planarity(H)[0]: continue
        keys=[]
        for T in c:
            key=(T,)
            constraints[key]=(row(T),p)
            keys.append(key)
        if len(c)==2:
            constraints[c]=(row(c[0])|row(c[1]),2*p)
            keys.append(c)
        components.append((sum(1<<u for T in c for u in T),c,keys))
    def solve(keys):
        keys=list(dict.fromkeys(keys))
        A=np.array([constraints[t][0] for t in keys],dtype=int) if keys else None
        b=[constraints[t][1] for t in keys]
        r=linprog(np.zeros(len(M)),A_eq=eq,b_eq=np.array(rhs,float),
                  A_ub=None if A is None else -A,b_ub=None if not b else -np.array(b,float),
                  method="highs-ds")
        if not r.success:
            assert r.status==2
            return None
        supp=np.flatnonzero(r.x>0)
        z=[F(float(r.x[i])).limit_denominator(10**7) for i in supp]
        def ok():
            return (all(x>=0 for x in z) and
                    all(sum(x for i,x in zip(supp,z) if row[i])==v for row,v in zip(eq,rhs)) and
                    all(sum(x for i,x in zip(supp,z) if constraints[t][0][i])>=constraints[t][1] for t in keys))
        if not ok():
            import sympy as sy
            from scipy.linalg import qr
            active=eq[:,supp]
            br=list(rhs)
            if A is not None:
                for j in np.flatnonzero(np.abs(A@r.x-np.array(b,float))<1e-8):
                    active=np.vstack([active,A[j,supp]])
                    br.append(b[j])
            piv=qr(active.T.astype(float),pivoting=True,mode="economic")[2][:len(supp)]
            z=[F(x) for x in sy.Matrix(active[piv].tolist()).inv()*sy.Matrix([br[j] for j in piv])]
            assert ok()
        return list(zip(map(int,M[supp]),z))
    universal=solve(constraints)
    dist=Counter()
    bad=[]
    def visit(i,used,H,cs,keys):
        dist[len(cs)]+=1
        if universal is None and solve(keys) is None:
            bad.append((cs,sorted(H.edges())))
        for j in range(i,len(components)):
            U,c,ks=components[j]
            if used&U: continue
            h=H.copy(); add(h,c)
            if nx.check_planarity(h)[0]:
                assert max(dict(h.degree()).values())<=3 and not any(nx.triangles(h).values())
                visit(j+1,used|U,h,cs+[c],keys+ks)
    visit(0,0,G,[],[])
    return len(ports),len(components),dist,universal,bad

for n,ls in cat.items():
    totals=Counter(); univ=0; shapes=0
    for i,code in enumerate(ls):
        a,b,d,z,bad=analyze(nx.from_graph6_bytes(code.encode()))
        totals.update(d); shapes+=b; univ+=z is not None
        print("core",n,i,"ports",a,"components",b,"extensions",sum(d.values())-1,"universal",z is not None,"suspects",bad[:1],flush=True)
        if n=="8" and z is not None:
            print("order8 core",code,"common distribution",[(hex(s),str(q)) for s,q in z])
    print("order summary",n,"cores",len(ls),"components",shapes,"extension counts incl empty",dict(sorted(totals.items())),"universal",univ,flush=True)
```
