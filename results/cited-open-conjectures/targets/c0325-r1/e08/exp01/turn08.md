```python
from itertools import combinations as C, permutations, product
from collections import Counter, defaultdict
from functools import lru_cache
from threading import Timer
from time import monotonic
from hashlib import sha256
import struct, zlib, base64
from pysat.solvers import Solver

# Restriction of the joint sweep to the case where one color has two
# p-pencil groups. Decone the DUAL line arrangement at p. The two red
# parallel families form a rectangular grid; do not assume equal spacing.
s = r"""c-m#v%}*Og7{~EvcGs8$0>#)sc-_SYV=%>FFfVq>JDAsyoN}pz)U;BSzo7>xYH1WjL`|g}N!34~Rgb;2ROzXWluK2$J)}|(J><Y4tx(lg{m$$f+eFqU@%-l5*`4w1a9zeCmW1U@iA+S4ToT>-N99N_OH<HVZnkAWmSkUQq)uYeFTcr6bx*C5$D~LeA}^&y(u_%~t2di1Y2$k+NOiVFtsYmY>e?IRMLBvUk4G)3mxwq)dZzkKGGCD-qqeE3%m%3HC$UX(rc$&QWUr!P&|FoW4Mj^&SI*K=#lLpYK8ZP8m0{%l;JSC@C-pQ)%UA03nMosZT$TPvI>7Y@VpXKSnA&-2E7QM8Ba$FL3|8?wxuqVfaErtDT~fc=Pp^>b+9T4+>PU;fK97Tub^2Ae&9A*Lw^{Ei(jtTMjo9jun(MJ?XXJ$Y>C{%YNf%vPMrB<b#?{sD%kT0?t;cP%XA)wY^h|A;Bw^OwPqs-CW|d3H^|)S7%d~dl7I~=^O<R(Zo9v<np7PV+-fr5aosqBEnK9E}>gh}CJ##=SY_9P8bk86o?eVQL*RxyZ3f($jcK$td^&eUPDHPdDzDLC4J!mBPGiys!dYO;k{wu3YU8A&)+tO*~RU^&PCu{P7Tvn&5ZCt-OIuDa~R`j&f)64F9wWnj;GT%c%uCuOj$5bD(cP`eym$P}V`nZcj&zjtqQ?+lhUPccE&!f{1bN=%yRhb?Jwbkj}oW=ior~28cx*y!fQsw&`nGpxf4l7^#Am^VK)#=BkcJD&^(9~W`Kgl^}+>7~(Nry8k%3j|$GfT@8Sy!K{(@B30Ps|#mP4;rq2`c@Wm1^J4Te2wkxIQNByu&HReK&9OeaW0RF_Y<vQ*|d_IswAx)qc;5yhD4Jy;HvCL^c`!-@HC+cBIB!k&<ss`XA{I)#Y*g+$z|?C>MJ+3i|ym2B)Jx){43Jn+3faiu$a&(DOw>pBuZp^S0^H`CZ=c&(za`e|8kj9xe6Mvwwa*?@_9{=U3BHJfCB^=gYTjM!6)<RV}~G7;AEi`#)emM%DBko3r7enNhz?$qo64Ya;5o`u@1${b7_JjvanA|2*&$;Y1Q<AiR6RdnNK3QW(SnEd>iU9E1=?E$UE@1~fu{nh-%VqKKgdt!Tqlw4(!^=t4Jo;319#`jNsQhLFZEMv%cM#*oDXa+t&vrZIy&3b=+@%wZmSUQ1ZU3RY3X8rHFaO>ALXT-Ly44P55yGFO+mx;&f9v$)*HWh|FEk2-yFd90PkT6wIM$FJtGULNb^@%wq4&mQA=teeNF>oK0kcpmHEu?`;V;F(V^;z*zm14v;ILr7y7uVVxmjA9H~jAH^hOkxVtn86#E#T*u}h$U=cTawHn$ulN-wj|G%<i7kRf`bsks6`#>(SSxYA%bQ^5rh6K)`~V<MLRmsi7s@b2XQ3O4}CxV8A2Mv7(oW37(*5l$YBywn8pn9DBv1qF^739U>Pe|MG<RQ#|AdBg>CsC9%&%K"""
raw=zlib.decompress(base64.b85decode(s))
assert sha256(raw).hexdigest()=="c9305a05b936ef5a351e0a897692508f2730bb346813e690b5f1d40c1952012a"
words=iter(struct.unpack("<"+"H"*(len(raw)//2),raw))
def bits(x): return [i for i in range(x.bit_length()) if x>>i&1]
data={}
for _ in range(next(words)):
    idx=next(words)
    G=[next(words) for _ in range(next(words))]
    A=[next(words) for _ in range(next(words))]
    G+= [1<<i for i in bits(511^sum(G))]
    for i,j in C(range(9),2):
        m=(1<<i)|(1<<j)
        if not any(m&x==m for x in G+A): A.append(m)
    data[idx]=(tuple(sorted(G)),tuple(sorted(A)))
ids=list(data)
pairs=[(ids[a],ids[b]) for a,b in zip(words,words)]
cases=[]
for a,b in pairs:
    for r,z in ((a,b),(b,a)):
        if len(data[r][0])==2:
            cases.append((r,z)); break
print("Shard cases admitting a grid chart:",len(cases),"by red type",dict(Counter(r for r,z in cases)),flush=True)

class Form:
    def __init__(self): self.n=1; self.f=[[1]]
    def var(self): self.n+=1; return self.n
    def add(self,*l):
        if 1 not in l: self.f.append([x for x in l if x!=-1])
    def eq(self,u,v,*g):
        self.add(*g,-u,v); self.add(*g,u,-v)
    def mux(self,c,u,v):
        if u==v: return u
        x=self.var(); self.eq(x,u,-c); self.eq(x,v,c)
        return x
    def one(self,l):
        self.add(*l)
        for u,v in C(l,2): self.add(-u,-v)
    def order(self,n):
        o={}
        for i,j in C(range(n),2):
            x=self.var(); o[i,j]=x; o[j,i]=-x
        for i,j,k in C(range(n),3):
            self.add(-o[i,j],-o[j,k],o[i,k]); self.add(o[i,j],o[j,k],-o[i,k])
        return o

class Rank:
    # Ordered bands 0..2k: odd indices are exactly on a grid line.
    def __init__(self,F,k):
        self.le=[F.var() for _ in range(2*k)]
        self.hit=[]
        for i in range(2*k-1): F.add(-self.le[i],self.le[i+1])
        for i in range(k):
            lo,hi=self.le[2*i:2*i+2]; h=F.var(); self.hit.append(h)
            F.add(-h,-lo); F.add(-h,hi); F.add(lo,-hi,h)

def grid(v,h,G,A,unsafe=True,sym=True):
    F=Form(); n=sum(g.bit_count() for g in G); m=len(A)
    cg={i:k for k,g in enumerate(G) for i in bits(g)}
    node={(i,j):w for w,a in enumerate(A) for i in bits(a) for j in bits(a) if i!=j}
    # Slopes of the blue parallel classes, and the zero slope.
    so=F.order(len(G)+1); pos=[so[len(G),cg[i]] for i in range(n)]
    intercept={}
    for g in G:
        pts=bits(g)
        for (i,j),x in F.order(len(pts)).items(): intercept[pts[i],pts[j]]=x
    if sym:
        cells=defaultdict(list)
        for i in range(n):
            cells[G[cg[i]].bit_count(),tuple(sorted(x.bit_count() for x in A if x>>i&1))].append(i)
        cells=list(cells.values()); autos=[]
        for pp in product(*(permutations(c) for c in cells)):
            t=list(range(n))
            for c,q in zip(cells,pp):
                for i,j in zip(c,q): t[i]=j
            if all(sum(1<<t[i] for i in bits(x)) in G for x in G) and all(sum(1<<t[i] for i in bits(x)) in A for x in A):
                autos.append(t)
        for i in range(n):
            for j in {g[i] for g in autos}-{i}:
                F.add(intercept[i,j] if cg[i]==cg[j] else so[cg[i],cg[j]])
            autos=[g for g in autos if g[i]==i]
    # Position of each nonparallel blue-blue vertex among the grid lines.
    W=[(Rank(F,v),Rank(F,h)) for _ in A]
    for x,y in W: F.one(x.hit+y.hit)
    for d,k in enumerate((v,h)):
        for t in range(k):
            if unsafe: F.add(*(w[d].hit[t] for w in W))
            for b in range(n):
                vals=[w[d].hit[t] for w,a in zip(W,A) if a>>b&1]
                for u,z in C(vals,2): F.add(-u,-z)
    # Y[b,i] is the y band at vertical i; X[b,j] the x band at horizontal j.
    Y=[[Rank(F,h) for _ in range(v)] for b in range(n)]
    X=[[Rank(F,v) for _ in range(h)] for b in range(n)]
    for i in range(v):
        for j in range(h):
            F.one([Y[b][i].hit[j] for b in range(n)])
            for b in range(n):
                y=Y[b][i]; x=X[b][j]
                F.eq(y.hit[j],x.hit[i])
                F.eq(y.le[2*j],-x.le[2*i+1],-pos[b])
                F.eq(y.le[2*j],x.le[2*i],pos[b])
    if unsafe:
        for b in range(n): F.add(*(t for q in Y[b] for t in q.hit))
    for w,a in enumerate(A):
        x,y=W[w]
        for b in bits(a):
            for i in range(v):
                for u,z in zip(Y[b][i].le,y.le): F.eq(u,z,-x.hit[i])
            for j in range(h):
                for u,z in zip(X[b][j].le,x.le): F.eq(u,z,-y.hit[j])

    # Strict order of intersections along each grid line. For two blue
    # graphs f_b,f_c, sign(f_c-f_b) is slope-difference sign times
    # sign(x-x_bc); for inverse graphs use the reciprocal slopes instead.
    dif={}
    for b,c in C(range(n),2):
        if cg[b]!=cg[c]:
            k=so[cg[b],cg[c]]
            dif[0,b,c]=k
            same=F.mux(pos[b],pos[c],-pos[c])
            dif[1,b,c]=F.mux(same,-k,k)
    for d,(levels,bands) in enumerate(((v,Y),(h,X))):
        for j in range(levels):
            o={}
            for b,c in C(range(n),2):
                if cg[b]==cg[c]:
                    p=intercept[b,c]
                    t=p if d==0 else F.mux(pos[b],-p,p)
                    u,z=t,-t
                else:
                    t=dif[d,b,c]; rank=W[node[b,c]][d]
                    left=rank.le[2*j]; right=-rank.le[2*j+1]
                    u=F.mux(t,left,right); z=F.mux(t,right,left)
                o[b,c]=u; o[c,b]=z
                for l,r in zip(bands[b][j].le,bands[c][j].le):
                    # rank(b)>rank(c) implies strict c<b; symmetric case.
                    F.add(l,-r,z); F.add(-l,r,u)
            for b,c,e in permutations(range(n),3):
                F.add(o[b,c],o[c,e],-o[b,e])
    # Each blue-only 3-wire restriction must itself be an allowable
    # wiring. Chronology need only be compared on pairs sharing a wire;
    # rank comparisons here never require unrelated vertices to differ.
    ordx=F.order(m)
    for u,z in C(range(m),2):
        shared=A[u]&A[z]
        if not shared: continue
        b=bits(shared)[0]; t=ordx[u,z]
        for p,q in zip(W[u][0].le,W[z][0].le):
            F.add(-t,-q,p); F.add(t,-p,q)
        ty=F.mux(pos[b],t,-t)
        for p,q in zip(W[u][1].le,W[z][1].le):
            F.add(-ty,-q,p); F.add(ty,-p,q)
    for q in C(range(n),3):
        if len({cg[b] for b in q})==1: continue
        if len({cg[b] for b in q})==2:
            b,c,e=next((b,c,e) for b,c,e in permutations(q) if b<c and cg[b]==cg[c])
            t=ordx[node[b,e],node[c,e]]
            F.eq(t,intercept[b,c],-so[cg[b],cg[e]])
            F.eq(t,-intercept[b,c],so[cg[b],cg[e]])
        else:
            if node[q[0],q[1]]==node[q[1],q[2]]: continue
            for b,c,e in permutations(q):
                if b>e: continue
                x,y,z=node[b,c],node[b,e],node[c,e]
                t,u=so[cg[b],cg[c]],so[cg[c],cg[e]]
                F.eq(ordx[x,y],ordx[y,z],-t,-u)
                F.eq(ordx[x,y],ordx[y,z],t,u)
    return F,W,Y

def run(v,h,G,A,timeout,unsafe=True):
    F,W,Y=grid(v,h,G,A,unsafe)
    with Solver(name='g4',bootstrap_with=F.f) as sol:
        clock=Timer(timeout,sol.interrupt); clock.start()
        try: res=sol.solve_limited(expect_interrupt=True)
        finally: clock.cancel(); clock.join()
        if res:
            model=set(sol.get_model())
            vertices=[next((d,k) for d,r in enumerate(q) for k,u in enumerate(r.hit) if u in model) for q in W]
            owners=[[next(b for b in range(len(Y)) if Y[b][i].hit[j] in model) for j in range(h)] for i in range(v)]
            return res,(vertices,owners)
        return res,sol.accum_stats()['conflicts']

# Nontrivial positive control: verticals x=0,2, horizontals y=0,2;
# four blues y=x, x+2, x-2, -x+4 would double-cover (2,2).
# Instead use the two diagonals y=x and y=2-x, and include x=1 as a
# vertex owner only in a separate chart. Here use parallel translates
# covering the 2x2 grid and no blue-blue vertex (safe red allowed).
ans,_=run(2,2,(7,),(),5,False)
assert ans is True
# Exact nonparallel positive control: y=x, y=x+1, y=2x-2 at x=0,1
# is not a suitable covering. Build a verified control by searching small
# integer lines on a 2x2 grid, requiring at least one blue-blue vertex.
from fractions import Fraction
gridpts=set(product((0,1),(0,1)))
pool=[(m,b) for m in (-3,-2,-1,1,2,3) for b in range(-3,4)
      if any(m*x+b==y for x,y in gridpts)]
found=False
for lines in C(pool,4):
    if not all(sum(m*x+b==y for m,b in lines)==1 for x,y in gridpts): continue
    groups=defaultdict(int); nodes=defaultdict(int)
    for i,(m,b) in enumerate(lines): groups[m]|=1<<i
    for i,j in C(range(4),2):
        m,b=lines[i]; n,c=lines[j]
        if m==n: continue
        x=Fraction(c-b,m-n); y=m*x+b
        if (x in (0,1))==(y in (0,1)): break
        nodes[x,y]|=(1<<i)|(1<<j)
    else:
        if not nodes: continue
        ans,_=run(2,2,tuple(groups.values()),tuple(nodes.values()),5,False)
        assert ans is True,(lines,groups,nodes)
        print("Exact rational positive control",lines,"vertices",dict(nodes),flush=True)
        found=True; break
if not found:
    # 2x1: y=x and y=1-x meet away from both axes of the grid; use
    # y=x and y=2x-2, crossing at (2,2), and add the vertical x=2
    # only if its grid point has a third blue. A simpler control is a
    # blue pencil on x=0 away from the single grid point there.
    # x=0,1, y=0: (0,0) on y=x, (1,0) on y=x-1; y=-x+1
    # would double-cover. Use lines y=x, y=2x-2, y=2x instead on a
    # single vertical/horizontal; exactly one passes through (0,0).
    # At x=0 the other two can concur there at height 2, with both
    # parallel to neither axis and crossing y=x on y=0 impossible.
    # Use instead a 1x1 with just two lines meeting at y=0 outside
    # the grid, one extra parallel translate through the grid is not
    # needed: the second line need not own a grid vertex in this control.
    assert run(1,1,(1,6),(3,5),5,False)[0] is True

start=monotonic(); counts=Counter(); outstanding=[]; results=[]
for r,z in cases:
    if monotonic()-start>242: outstanding.append((r,z)); continue
    v,h=sorted((x.bit_count() for x in data[r][0]),reverse=True)
    ans,info=run(v,h,*data[z],min(5.5,245-(monotonic()-start)))
    label="UNSAT" if ans is False else "sweep-SAT" if ans else "UNKNOWN"
    counts[label]+=1; results.append((r,z,label))
    if ans is not False: outstanding.append((r,z))
    if ans: print("Grid-sweep survivor",r,z,data[z],info,flush=True)
print("Joint grid sweep across all owners",dict(counts),"untried",len(cases)-len(results))
print("Explicit UNSAT pairs:",[t[:2] for t in results if t[2]=="UNSAT"])
print("Other pairs:",outstanding,"elapsed",round(monotonic()-start,1))
```
