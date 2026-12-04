```python
import base64, itertools as it, json, math, time, zlib
from collections import Counter
from fractions import Fraction
import networkx as nx
import numpy as np
from scipy.optimize import linprog

data = """c-pm^OK;mS41oX2kn=9<hGE!+lGQ>ff`JKgaEhT&iX5_AyIqI<_mPz3IJJ^UvR$-!N&G}neArC?F1{_kfB3nuzkf8aT0DRJu=w;<K0)~e!79+ufN|iUS<pBQfIS#^k^u_}Avxd_#DTXx?f{`h*b-_38pFV!J+!Tc9SP7t0}uy(8M}G_R7%s2Qm{q+BHG=35$)QPcDx{1hVUcN6g}yvMVrzBuZs*;v9OexZBGPVNh~3v!0_iS9D%f>XKnpF;H8U2l8S+2)mVfTFBIXuAd7;CruISyO6RM{ww6&X>}7aIe_QY(8*jl9ku}J|2@$`2r9|(Y@zXA?!uD#=lFew9_03iA(J0=013|HeaFi~f-)~>MQ^8TOo6{ma5xgMsc6bEatZ8;b>&w)QOx*<=XNjyu@yj9<9hUZD;Z-@BX#kzpVCk8DH6O9&4`E9pM=f#l`A*`-mBkG|Kv08CDeqU{X9Vq5tWqJ@TQ7%O7PKJ8GzZtCD(rAIW7KeS(#ninH6?e9eKWa*`sO9nLVfw%onbCL^61JJJdxQ3`@Y0br`Ik(Ixc%mNQQ;+#++q9se!%&ZgyN0a<k)tx%V~P8~!^Bx84pn{cJS%LUpgUL(<QT&$#GW$55pCwd?^SS59CKZb==o0@WQ?+;|4AoSX67IHxk+s_i=!x3F#wxxo%#>bc2ti(D7q2v^==emy=vw=w=(#O?I8Sd@3bbT#LO|IWoNtH-yv6WJlSoaZuQ)9LGG;@Ws=F_x>&?11HVupQS->JNF`a(}qSz3mU_`gRs?8Y=8i$GxF1#QY$sVNdhpw3P=r&wA+9<L<Jr<T}c`*EsH3?}m4zCg*CYjni`(Dfje!?$HM*vtlPe9U%4x0#^cB!{ppGMDG~K#klJ{F1SkW4LekGbM*E8fPu^Tu!1}2BwD`89q(s>+j2fT<p(2bGS@{l-g7a-f4e?e=wQ*afva}N^WX8@^tqLD^ZaZ)cf7tPWe26p^)=@{uu0l?I}>-^yWJSWeQ)2Z`gToQqS^`1t<P1FYiqg4EmKrdjcF%OMrI&PkRJv;Vk7C%>l>~U3-iOEE4&Lk3V9MCWe2BD*QM!rtL2)GGb?v+ZpB=avcoWr(~bJmxz*<NbT@yBdeOg51@1p+o_g=MxsuIC)~4f{?(%#J?#aGIT*Xt-bC)Bz=k++(4u>9g0`7Ue$mZtTp`IJMiI@DW*N)1_XD2S-3|#ZGX}BT(O0;Hj&*P1|>{skt;15OIf^)mXwc>9qgW>xC=c}%sfxC|Pu~TrD-MML<uW$DiX3P((&@ENczoROz`4ty_zVqNe<6Ry7tw^|YK>q&&<g{%U&;R}d$ikUF"""
cat=json.loads(zlib.decompress(base64.b85decode(data)))
assert [len(cat[str(n)]) for n in (8,16,24,32)]==[1,6,16,84]
start=time.monotonic()

def attach(H,c):
    h=len(H)
    H.add_edges_from((h+j,u) for j,T in enumerate(c) for u in T)
    if len(c)==2: H.add_edge(h,h+1)

def legal(H):
    return (max(dict(H.degree()).values())<=3 and not any(nx.triangles(H).values())
            and nx.check_planarity(H)[0])

def analyze(G):
    n=len(G)
    assert nx.is_connected(G) and legal(G) and min(dict(G.degree()).values())>=2
    P=[u for u in sorted(G) if G.degree(u)==2]
    allsets=list(nx.find_cliques(nx.complement(G)))
    k=max(map(len,allsets))
    assert 8*k==3*n
    S=np.array(sorted(sum(1<<u for u in I) for I in allsets if len(I)==k),dtype=np.int64)
    M=np.vstack([np.ones(len(S),np.int8)]+[((S>>u)&1).astype(np.int8) for u in range(n)])
    target=np.array([8]+[3]*n)
    sides={d:[T for T in it.combinations(P,d) if not any(G.has_edge(x,y) for x,y in it.combinations(T,2))]
           for d in (1,2,3)}
    candidates=[(T,) for d in (2,3) for T in sides[d]]
    candidates.extend((T,U) for T,U in it.combinations(sides[1]+sides[2],2) if set(T).isdisjoint(U))
    comps=[]; cmask=[]; R={}; demands={}
    for c in candidates:
        H=G.copy();attach(H,c)
        if not legal(H):continue
        cmask.append(sum(1<<u for T in c for u in T));comps.append(c)
        for T in c:
            R[T,]=((S&sum(1<<u for u in T))==0).astype(np.int8)
            demands[T,]=3
        if len(c)==2:
            R[c]=R[c[0],]|R[c[1],];demands[c]=6
    def solve(keys):
        keys=list(dict.fromkeys(keys))
        A=np.array([R[t] for t in keys],np.int8).reshape((len(keys),len(S)))
        b=np.array([demands[t] for t in keys],int)
        res=linprog(np.zeros(len(S)),A_eq=M,b_eq=target,
                    A_ub=-A if keys else None,b_ub=-b if keys else None,method="highs-ds")
        if not res.success:
            assert res.status==2,res.message
            return None
        idx=np.flatnonzero(res.x>1e-10)
        z=[Fraction(float(x)).limit_denominator(10**7) for x in res.x[idx]]
        def certify():
            den=math.lcm(*(x.denominator for x in z))
            w=np.array([int(x*den) for x in z],dtype=object)
            return (min(w)>=0 and all(M[:,idx]@w==target.astype(object)*den)
                    and all(A[:,idx]@w>=b.astype(object)*den))
        if not certify():
            from scipy.linalg import qr
            import sympy as sp
            act=np.flatnonzero(abs(A@res.x-b)<1e-8)
            rows=np.vstack((M[:,idx],A[act][:,idx]))
            rhs=np.concatenate((target,b[act]))
            piv=qr(rows.T.astype(float),mode="economic",pivoting=True)[2][:len(idx)]
            z=list(map(Fraction,sp.Matrix(rows[piv].tolist()).inv()*sp.Matrix(rhs[piv].tolist())))
            assert certify()
        return [(int(S[i]),x/8) for i,x in zip(idx,z)]
    cert=solve(R)
    count=Counter(); bad=[]; dens=[]; exemplar=None
    def rec(H,used,i,ids,keys):
        nonlocal exemplar
        count[len(ids)]+=1
        z=cert if cert is not None else solve(keys)
        if z is None:
            bad.append((ids,[comps[j] for j in ids],sorted(H.edges())))
        else:
            den=math.lcm(*(x.denominator for _,x in z))
            dens.append(den)
            if exemplar is None or len(ids)>len(exemplar[0]):
                exemplar=([comps[j] for j in ids],z)
        for j in range(i,len(comps)):
            if used&cmask[j]:continue
            c=comps[j];h=H.copy();attach(h,c)
            if legal(h):
                ks=[(T,) for T in c]+([c] if len(c)==2 else [])
                rec(h,used|cmask[j],j+1,ids+[j],keys+ks)
    rec(G,0,0,[],[])
    return count,Counter(tuple(map(len,c)) for c in comps),cert is not None,bad,max(dens,default=0),exemplar

for sn,ls in cat.items():
    counts=Counter(); shapes=Counter(); universal=0; D=0; maxcomp=0; failures=0; hard=[]
    for i,code in enumerate(ls):
        a,b,ok,bad,d,ex=analyze(nx.from_graph6_bytes(code.encode()))
        counts.update(a);shapes.update(b);universal+=ok;failures+=len(bad);D=max(D,d)
        if not ok:hard.append(i)
        if bad:
            print("CANDIDATE",sn,i,code,bad[0],flush=True)
            raise SystemExit
        if max(a)>maxcomp:
            maxcomp=max(a)
            if sn=="32":
                cs,z=ex
                print("example",code,"components",cs,"cert",[(hex(s),str(q)) for s,q in z],flush=True)
    print("ORDER",sn,"total cores",len(ls),"universal exact",universal,"nonuniversal core ids",hard,
          "legal component shapes",dict(shapes),"legal extensions by component count",dict(sorted(counts.items())),
          "infeasible",failures,"max certificate denominator",D,"seconds",round(time.monotonic()-start,1),flush=True)
```
