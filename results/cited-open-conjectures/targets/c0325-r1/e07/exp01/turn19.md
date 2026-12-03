```python
from itertools import combinations, permutations
from collections import Counter
from functools import lru_cache
import base64, zlib, time
from pysat.solvers import Solver

blob="""c-p<1Tbkq`2u9y)6)r&#QTM;G!AlZjE<LG8J=8bdQ_-A;UjzlCVFO^mpdk|tut6ll&agMkhNB5+qBVfYfRle6%16c!<&nOO1Q{%26Ph3cWUP^g<p-AsC$58JfFm%3Y`je1WrPp%dV-J4tw_NOMIL;h@Qs2#GVgSX%@Xn)7m@>p49qBO8wS6?5C-Zn5?d340ZZGHUOp_3$X6&cqD+R#3WhTtQ9d#I=Hr4AMt&-kr+~3xaK(tJV#weok&lb-FtSr*2xS38`N;1fdn7v|$fN>@J_v$1N$^~@Kz=>i#S)^A@Nr22L*|yDD~8O0fy4@eg0NX)!HD!BtAHUxZ>`~~HDtDG4gL^J$5__sh7miAYz=Ns5sl<oLi`ZU#Q<#LU_Wp`<A|F%R&fZ2Q{w3DQI;&-inNBI*&I0@`5O*beN*H?Ri$2wgKzx8olL3PgMYx0?Xj-fSpBlFNNg({L5bs5A1C&R8XR@(=$DP9Z7oaq$ofc19Jls3hB0sFbHqb9J+a3c$7=lWlf!8Z9_Q<&?z5d%W!R!qk4hXTe%Uzi$l<1Q$d@$4({Z;AT|BM(izf|^VZ9vUha2o6I`v8%f36qm;)ig&P6^$R9v_qAu~Lxlx8xW;Y-c0L3uJ;rf-b{$3?h-j;Q0ek{9#v!Hk+d&Gi#EsMbG~2Iq41=co>!;d@U4gL81It^!17)pOmE`la+cU$`gdb!5SQm!Znb-Vp%})dXX8cQ!+@H4U)})=O8l63Q`s=Zl1yTEeJ0a3+?h!KBR+ZwL)6AHmIfSbb=v}2PZWfo(6HKW$aV}x+mC$iA(?*1iN5G9RZ#Y;ADbzYu^h2xBPS1)4@3vggYxh+@+o1Xg0zjtH>36M!3i*!1<{NeCCLu5I8u3)e%l>vo0vOFdN~R{$Hds#Sz&Gb0cH5!C$3e+{*QA272R(@W)Bx&H37PqO_c`0R>%@ixbCE2=S6&Hk9}iltW_00}2RAQbg%Ya$s@8k+A)Mf3uCvIhF<wYWCn;dyI$E*&e87kN-U&2k)laBW;_?ok3y;!_6Qx8RjaM9ANzFp&CyzjGyeCFD?$ivzkTzaF6fSPIC``9bx_6BKh*bnJE8dm)BFf#jtJnUv4qRV=pflQ3WF-bkCM-Fr!H2xnaPPlnO@D!&oj;>;*<=jbPO<mTRR2VL9VDvqk`Yj8PYEJQ5WQRL3X?)FE`I!}X*|Fx*6pbiGp2iBo!Q&<hM6FyPs}<Nh*3So}njNCdlFwxddXpBM=T|A-@XYnHYJvq~iBaa^t#e<IcR1CCLrXZDyGPNk~3^2=`dp4cN!ji)zpz1PP{B#SU{?PiX)c9%oc;v2eHyWI5+WEPysLYHx*9KiI=1IzIPY;h#IAF}YhW+Tni3SVp1Zn`Zt8Dd)WiX5G0%ZD0AI^p1%zTsy&>3ze(5|mi}v)N^5mp3tXQu7bQqyh1)^#{`1=sKbC2NKMNc;5DtUpN`!dD9OhHy7fYmLEto5#rm1A4pz<;$gcFB%V(3yx9j*P@#C%>H{fiQ~XDx52U0)@vzMYt({KsyvYYGXiz+C@j;7|DZXj&K|3>ae%s!ImNY0HHus?Qb1A-R?Lo`aDV{g>pbZ)n58Has##h<z-%UMNcRsu39xEX4vd-7tMF>{G5?@?yAiz|R>n5iINh^z1p8!tv$@6wAL}#dk-gXBaO9NO5#qwC5DsJ6hec#trb5U(6s`z7{nDasbd^oM$Xh@T0FyltEKQ~?li~f6>a7wfK_2|?R%7n;8I-X=_<pw82Jlj5}I61EEaJo}5;)+w;6?AdBgO?F!-Eta^6!$2<=R&y0Sqf9Mn-qR1=cEkuRMGPM8z3D~J5aFFD_uKOCweAr7efyAt|cYMb@p3fyNs-e^HA0<rWZIWqIStnx6m6&y9CNSj|BY>0$qgf"""
jobs={}
for line in zlib.decompress(base64.b85decode(blob)).decode().splitlines():
    j,*v=map(int,line.split()); sides=[]
    for n in (8,10):
        g,l,*v=v
        sides.append((tuple(v[:g]),tuple(sorted(v[g:g+l],key=lambda t:(-t.bit_count(),t)))))
        v=v[g+l:]
    assert not v
    jobs[j]=tuple(sides)
assert len(jobs)==111
def bits(m):
    return [i for i in range(m.bit_length()) if m>>i&1]

@lru_cache(None)
def aut(n,G,L):
    # A full permutation is accepted only if it preserves both line families.
    color=[(next(g.bit_count() for g in G if g>>i&1),
            tuple(sorted(t.bit_count() for t in L if t>>i&1))) for i in range(n)]
    cl=[[0]*n for _ in range(n)]
    for tag,T in [(1,G),(2,L)]:
        for t in T:
            for i,j in combinations(bits(t),2):
                cl[i][j]=cl[j][i]=tag*100+t.bit_count()
    order=sorted(range(n),key=lambda i:color.count(color[i]))
    f=[-1]*n;ans=[]
    def visit(k,used):
        if k==n:
            if all({sum(1<<f[i] for i in bits(t)) for t in T}==set(T) for T in (G,L)):
                ans.append(tuple(f))
            return
        i=order[k]
        for j in range(n):
            if used>>j&1 or color[i]!=color[j]:continue
            if all(cl[i][u]==cl[j][f[u]] for u in order[:k]):
                f[i]=j;visit(k+1,used|1<<j)
    visit(0,0)
    return tuple(ans)

class CNF:
    def __init__(self):
        self.n=1;self.cs=[[1]]
    def var(self):
        self.n+=1;return self.n
    def add(self,*l):
        if 1 not in l:self.cs.append([v for v in l if v!=-1])
    def any(self,T):
        t=self.var()
        self.add(-t,*T)
        for u in T:self.add(t,-u)
        return t
    def one(self,T):
        self.add(*T)
        for a,b in combinations(T,2):self.add(-a,-b)

def instance(S,r,geom):
    (G,L),(H,V)=S
    inf=V[0];dirs=[8+i for i in bits(inf)]
    F=CNF();X=[[F.var() for k in range(10)] for l in L]
    Y=[[F.var() for k in range(8)] for l in V]
    F.add(Y[0][r])
    for row in X+Y:F.one(row)
    for n,m,ls,vs,Z,Zopp in [(8,10,L,V,X,Y),(10,8,V,L,Y,X)]:
        for u in range(n):
            # One bundle per point. Include its exact number of ordinary
            # cells implicitly: all incident same-color secants have
            # different owners, none in a bundle-owned mixed cell.
            inc=[i for i,l in enumerate(ls) if l>>u&1]
            cap=m-len(inc)
            for c in range(m):
                for i,j in combinations(inc,2):F.add(-Z[i][c],-Z[j][c])
            allowed=[j for j,t in enumerate(vs) if t.bit_count()<=cap]
            for j in set(range(len(vs)))-set(allowed):F.add(-Zopp[j][u])
            bundles=[]
            def rec(start,t,js):
                if js:
                    a=F.var();bundles.append((a,tuple(js),t))
                    for j in js:F.add(-a,Zopp[j][u])
                    for j in range(len(vs)):
                        if j not in js:F.add(-a,-Zopp[j][u])
                for k in range(start,len(allowed)):
                    j=allowed[k];v=vs[j]
                    if not v&t and (v|t).bit_count()<=cap:rec(k+1,t|v,js+[j])
            rec(0,0,[])
            F.add(*(a for a,_,_ in bundles))
            for j in allowed:F.add(-Zopp[j][u],*(a for a,s,_ in bundles if j in s))
            for c in range(m):
                q=F.any([Z[i][c] for i in inc])
                for a,_,t in bundles:
                    if t>>c&1:F.add(-a,-q)
                F.add(-q,*(a for a,s,t in bundles if not t>>c&1))
    # Canonicalize the sequence of red-secant owners under blue
    # automorphisms fixing the distinguished infinity line. If a
    # permutation lowers this entry, an earlier entry must have moved.
    mov={}
    for f in aut(10,H,V):
        if sum(1<<f[i] for i in bits(inf))!=inf:continue
        support=sum(1<<i for i,j in enumerate(f) if i!=j)
        for i,j in enumerate(f):
            if j<i:mov.setdefault(i,set()).add(support)
    masks={}
    for c,ts in mov.items():
        for t in ts:
            if not any(t!=v and (t&v)==v for v in ts):
                masks.setdefault(t,[]).append(c)
    for mask,cs in masks.items():
        seen=-1
        for row in X:
            for c in cs:F.add(seen,-row[c])
            seen=F.any([seen]+[row[i] for i in bits(mask)])
    if not geom:return F,X,Y
    # Send the selected blue secant to infinity; its red owner r is
    # the vertical direction. At each finite marked slope s, the
    # affine points have a weak order by y-s*x. Collinearity at that
    # direction is exactly equality in this order, not a one-way test.
    finite=sorted(set(range(19))-{r,*dirs})
    def tie(a,b,c):
        t=sorted((a,b,c))
        if t[-1]==18:
            i,j=t[:2]
            if i<8<=j:return -1
            g,off=(H,8) if i>=8 else (G,0)
            return 1 if any((z>>(i-off))&(z>>(j-off))&1 for z in g) else -1
        nr=sum(v<8 for v in t)
        if nr==0 or nr==3:
            fam,off=(G+L,0) if nr==3 else (H+V,8)
            m=sum(1<<(i-off) for i in t)
            return 1 if any((s&m)==m for s in fam) else -1
        i,j,k=t if nr==2 else (t[1]-8,t[2]-8,t[0])
        m=(1<<i)|(1<<j)
        fam,Z,c=(L,X,k-8) if nr==2 else (V,Y,k)
        return next((row[c] for s,row in zip(fam,Z) if s&m==m),-1)
    def weak(d):
        le={}
        for i,j in combinations(finite,2):
            a=F.var();b=F.var();t=tie(d,i,j)
            le[i,j]=a;le[j,i]=b
            F.add(a,b);F.add(-a,-b,t);F.add(-t,a);F.add(-t,b)
        for i,j,k in permutations(finite,3):F.add(-le[i,j],-le[j,k],le[i,k])
        return le
    x=weak(r);z={d:weak(d) for d in dirs}
    slope={}
    for d,e in combinations(dirs,2):
        v=F.var();slope[d,e]=v;slope[e,d]=-v
    for d,e,h in permutations(dirs,3):F.add(-slope[d,e],-slope[e,h],slope[d,h])
    # x_i <= x_j implies (y_i-s*x_i)-(y_j-s*x_j) increases
    # weakly in s. If it is zero at one slope, the increase is
    # strict because the points are distinct.
    for i,j in permutations(finite,2):
        for d,e in permutations(dirs,2):
            F.add(-slope[d,e],-x[i,j],-z[d][j,i],-z[e][i,j])
    for i,j in combinations(finite,2):
        for d in dirs:F.add(-tie(r,i,j),-tie(d,i,j))
    # Reflect y to choose the slope orientation, and negate both
    # coordinates to choose the independent abscissa orientation.
    F.add(slope[dirs[0],dirs[1]])
    for i,j in combinations(finite,2):
        if tie(r,i,j)==-1:
            F.add(x[i,j]);break
    return F,X,Y

def branches(S):
    (G,L),(_,V)=S;a=aut(8,G,L)
    return [r for r in range(8) if min(f[r] for f in a)==r and
            sum(l>>r&1 for l in L)+V[0].bit_count()<=10]

def solve(S,r,geo,budget):
    F,X,Y=instance(S,r,geo)
    with Solver(name='cadical195',bootstrap_with=F.cs) as so:
        so.conf_budget(budget)
        val=so.solve_limited()
        if val:
            pos={v for v in so.get_model() if v>0}
            return val,tuple(tuple(next(i for i,v in enumerate(row) if v in pos)
                                   for row in Z) for Z in (X,Y))
        return val,None

def ob8(S,owners):
    (G,L),(H,V)=S
    li=[s|(1<<18) for s in G]+[(s<<8)|(1<<18) for s in H]
    li += [s|(1<<(8+c)) for s,c in zip(L,owners[0])]
    li += [(s<<8)|(1<<c) for s,c in zip(V,owners[1])]
    assert all((u&v).bit_count()<=1 for u,v in combinations(li,2))
    t=[[0]*19 for _ in range(19)]
    for s in li:
        for a,b in combinations(bits(s),2):t[a][b]=t[b][a]=s
    def third(a,b):return t[a][b]&~((1<<a)|(1<<b))
    for x in range(19):
        for i in range(19):
            for l in bits(third(x,i)):
                for j in range(19):
                    if (t[x][i]>>j)&1:continue
                    for m in bits(third(x,j)):
                        for k in bits(third(i,m)&~(t[x][i]|t[x][j])):
                            for n in bits(third(j,l)&third(x,k)):
                                for w in bits(third(i,j)&third(k,l)&third(m,n)):
                                    f=(x,i,j,k,l,m,n,w)
                                    if len(set(f))!=8:continue
                                    if sum((third(a,b)>>c)&1 for a,b,c in combinations(f,3))==8:return True
    return False

t0=time.monotonic();state={};tot=Counter()
queue=[(j,r) for j,S in jobs.items() for r in branches(S)]
print("residual jobs",len(jobs),"red-owner orbit branches",len(queue),flush=True)
for j,r in queue:
    if time.monotonic()-t0>85:break
    val,own=solve(jobs[j],r,False,2500)
    if val is False:state[j,r]='incidence UNSAT'
    elif val:tot['first abstract covers with obstruction' if ob8(jobs[j],own) else 'first covers without obstruction']+=1
print("incidence-only orbit branches closed",len(state),"first covers",dict(tot),flush=True)
examples=[]
for budget in (1800,12000,50000):
    for j,r in queue:
        if (j,r) in state:continue
        if time.monotonic()-t0>265:break
        val,own=solve(jobs[j],r,True,budget)
        if val is False:state[j,r]='affine order UNSAT'
        elif val:
            state[j,r]='order relaxation SAT'
            f=ob8(jobs[j],own)
            tot['order models with obstruction' if f else 'order models without obstruction']+=1
            if len(examples)<2:examples.append((j,r,own,f))
    print("budget",budget,"branch outcomes",dict(Counter(state.values())),flush=True)
    if time.monotonic()-t0>265 or len(state)==len(queue):break
closed=[j for j,S in jobs.items() if all('UNSAT' in state.get((j,r),'') for r in branches(S))]
print("fully excluded residual jobs",len(closed),"unresolved job IDs",sorted(set(jobs)-set(closed)),
      "total branches still unclassified",len(queue)-len(state),"model diagnostics",dict(tot))
print("order-model examples (id,red at infinity,secant owners,has eight-point obstruction)",examples)
```
