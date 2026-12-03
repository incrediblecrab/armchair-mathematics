```python
import base64, json, zlib
from collections import Counter, defaultdict
from itertools import combinations
import numpy as np
from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Solver

blob = r"""c-pm_?Uth;42EyWA0SD<Yw4N$zl{Mz3=q&N-QD&uYCAsr=8J%z&xaPfsKqSiZ_%4uJ|DHL${zv$(iBd`A6KMh)p`v>1@3S87=KCqitqm1aRk}f`0mer^s+AgxB8*>hj5|zWo!B<<}b1SDqJv*oWINPiOrAVy?(UHr~Odtbb-G^KMt4pKTCl}PBnO1V?ZJZ$JBy4oQwb!6az2}t_Hsi7w(JVS$`8M4Fe^_({2f*;lJ6_XqAqJ@fwdea8{cV&V_+q-638Fu6Qvx{=)lk5Cy?-RlNICIU6u`y_ksi;2drKK(sxGIt>l8(5uqt_*pbe|GoZ)@D%}x(kOhGvUd0b!*rGsUNl1&5wGY#us$x?1s%qlTEmUT(SGSK=(crDbWv&lx9@Z&;Ydyg$>9X2JJC*S1ZJ1(kDP8Zs<F%Puj6$m5j0+R5}DfTO5rRsORPf5898To-Db2zw;Ba!Xc4`xkgtOm<$R8}YiEPi?Zbe#BW-~$={PV;v(-*#)(h#%d{9cqJ+dQR-{&ZP1m{TyN`SjiuE};Cx{h*p>E0^`AljviSs}_cGD{;S1H<84ILFNLOynk;rAcruWxeebF^5Ryk0upIa5y)lVBvG3UEYNwZkLqp5|~|Lwo5D9B}sJACXciLYdF`?mGYEyrK}I=g3s-vEoTF6j5;43I-Qf8ZfKS~E=pPa!YqmT9Gw|7`y9+O%h}NqudMPe+XSn0IIX<I8oHLw=5TqMrOjqZKPbSoQhHWQK_QP9>e;XJ_*?Zn9!|1N6mp$NcR$y?r!y3f>?zwNyuN9gii}4UsJyN)O^Ay5?@FWnf_>&=erB4mW;!?~KBabAd8-X?Y=+Q4W<b+I_5j0aN+V2@ye|u}Gj6IbAY?$7W6KS|%2Er!%2G#wyM3A{jICy|a{v)5`*Z`}YbSVTUO3|l%MxSj#B80r@0oAdu<$)AveA#&iW$NW*e;6|&t@C8!305^nRkW5tFSVHdp$wWige4?t;0$*BSuWI4wKO!qd`WSR)=}Cb(%?H<8JUAZAPji6p}%xp^-Yu36)9_DXWIcC{kLM3b3j&k5T9l?Vw@0l0cJkz?1`#&I*};eCS8B9~~uv3|b|E<2b%a1e8W+1I(2{<W?deC-aTft17V$-lckX@t&)<$#g)<CAvu1h2x%A!wnMMH*lCnDWR1?MW>;_X6KcdSQXDjz(mG&md!Rt75kGC)0s&T6NLf=#%$v}_da5}PQ<*3DP=bdSbv>|%%Zrg`MwF6md6xiF$Gvm5xvgQyo?~uU1#7Sk15RUkXa^*bar0E6z8rZy8A)pA>9`IPD64$vFp%UXWMw-Rc77H%z%^ukI}J!clK3?by((1ed2m~OGpC&h4{kwnn}W4KFoZ(fG{KFZCeMgoAYYAaspJ+v7GmY?qSZ;N_F4{p|hPSNXFTO&MUmSD+V({r;bg(na0^n7iRE1jV{_i`t3Sp_1>y7ufXc6B-x?7s;uKL+Z%nyNNS4BURBmQHpO<fPE)L+Ydd15snwdj94+0R7S5z+bJC-EjRy@zpzE|AWV~~eQH_^d56|%4w;nWDiB4=jv~Z@_L1l_=Ch#3pGTgYE`M&v}!A&+yVHM~Z+=OB}#E*ln)2bEd+AUPgCXPFF<38;ax-($zGdeYBKa_2~GT%W}rWNgn9^Y9@A0x_C#PY%8_JfXnXn{{kcM={5VWnw5yv2K3i)nN$-Nh8AqilUTVHu&jz%ZcOFWDDhF*zaSV|(s%Z|MkRx`A!BJ5yRbENiho9wt1S@sQ!!*R>eYR6cB5gWvKUGg_OeUh&zP)`?<ReU10H)U-4urDGdSYdFeqbgN#OkkYN4lG0Hu#)_o(E!>QxXSYd74~48yIbO?mH!D1MytJkLb<#sI>A@Vl$ByUpq_BxX)*Gt#P1bv%-a032VrSRD6ujr^vEKBu(a`lkh>Z1emyzmCxx2Y$PE2RR`~jG4((8JYx2751sCNs3=NU0y;2gTg1(|d6wZnVM3Y?A@9W|Zl7ml}0*ADOX-S5*q_Pb3nI87;~t84M<s3~-gz7g-(8fVk!oUp$WZ__g0m3np5l<>Y#Z;ba`J;UhIy3lIZTxzD5IF&PblXJ_QGW<0gvL~J>*{IFO_QK3np+xhjvUP={U!dhx*}G`<6KcnkY-i2MwbER+t*e@yiH6m-j~8gbmeSobv~3oeFm06<5r92ch~FFJ6&fw!F-CvCpfIjbx)>4zRha3yqlO;r*>9&f%~p?gjf5f|q|q9;dO-1v0<vcmC|4#nFL7<{)DH4#8105QnN7uf2#WUD?xA42x7l5wox>b%Ww-@IU2OsR`v;~Q3g!"""
instances=json.loads(zlib.decompress(base64.b85decode(blob)))
assert len(instances)==70
V=range(13); ALL=8191
def mask(it): return sum(1<<int(i) for i in it)
def bits(m):
    m=int(m)
    while m:
        b=m&-m; yield b.bit_length()-1; m-=b
def transpose(G): return [mask(i for i in V if G[i]>>j&1) for j in V]
def reach(G,r,alive):
    seen=todo=1<<r
    while todo:
        b=todo&-todo; todo-=b
        add=G[b.bit_length()-1]&alive&~seen
        todo|=add; seen|=add
    return seen

sep=[mask(s) for l in range(3) for s in combinations(V,l)]
us=[]; ws=[]
for s in sep[14:]:
    rem=ALL^s; u=rem
    while u:
        if 2<=u.bit_count()<=9: us.append(u); ws.append(rem^u)
        u=(u-1)&rem
US=np.array(us,dtype=np.int32); WS=np.array(ws,dtype=np.int32)
pc=np.array([i.bit_count() for i in range(8192)],dtype=np.int16)
masks=np.arange(8192,dtype=np.int32)

def search(data):
    H,out,inc,intervals=data
    I=transpose(H)
    F=[mask(j for j in V if j!=i and (out[i]==3 or inc[j]==3)) for i in V]
    Fi=transpose(F)
    nr=[d-h.bit_count() for d,h in zip(out,H)]
    nc=[d-h.bit_count() for d,h in zip(inc,I)]
    br=np.zeros(8192,dtype=np.int32); bc=br.copy(); once=br.copy(); twice=br.copy()
    for i in V:
        br|=(pc[F[i]&~masks]<nr[i]).astype(np.int32)<<i
        bc|=(pc[Fi[i]&~masks]<nc[i]).astype(np.int32)<<i
        sel=(masks&(1<<i))!=0
        twice[sel]|=once[sel]&H[i]; once[sel]|=H[i]
    Y=once[US]&WS
    ok=(pc[Y]==1)&((twice[US]&WS)==0)&((br[WS]&US)==0)&((bc[US]&WS)==0)
    U=US[ok]; W=WS[ok]; Y=Y[ok]; size=pc[U]
    dom={}
    for x,y,lo,hi in intervals:
        keep=(Y==1<<y)&((U&(1<<x))!=0)&(size>=lo)&(size<=hi)
        dom[x,y]=(U[keep],W[keep])
    pairs=[(e,f,int(e[0]==f[0])) for e in dom for f in dom
           if e!=f and (e[1]==f[1] or e[0]==f[0])]
    while True:
        changed=False
        for e,f,k in pairs:
            ok=np.zeros(8192,dtype=bool); ok[dom[f][k]]=True
            for i in V:
                block=ok.reshape(-1,2,1<<i); block[:,1,:]|=block[:,0,:]
            keep=ok[ALL^dom[e][k]]
            if not np.all(keep):
                assert np.any(keep)
                dom[e]=tuple(g[keep] for g in dom[e]); changed=True
        if not changed: break

    pool=IDPool(); clauses=[]
    arc={(i,j):pool.id() for i in V for j in bits(F[i])}
    def card(method,lits,k):
        clauses.extend(method(lits=lits,bound=k,vpool=pool).clauses)
    for i in V:
        card(CardEnc.equals,[arc[i,j] for j in bits(F[i])],nr[i])
        card(CardEnc.equals,[arc[j,i] for j in bits(Fi[i])],nc[i])
    shores={}
    for x,y,lo,hi in intervals:
        u,w,s=([pool.id() for i in V] for k in range(3))
        shores[x,y]=u,w
        for i in V:
            clauses.extend(([u[i],w[i],s[i]],[-u[i],-w[i]],[-w[i],-s[i]],[-s[i],-u[i]]))
        clauses.extend(([u[x]],[w[y]]))
        card(CardEnc.equals,s,2); card(CardEnc.atleast,u,lo); card(CardEnc.atmost,u,hi)
        for i in V:
            for j in bits(H[i]):
                if (i,j)!=(x,y): clauses.append([-u[i],-w[j]])
            for j in bits(F[i]): clauses.append([-u[i],-w[j],-arc[i,j]])
        du,dw=dom[x,y]
        for arr,L in ((du,u),(dw,w)):
            possible=int(np.bitwise_or.reduce(arr)); forced=int(np.bitwise_and.reduce(arr))
            clauses.extend([[L[i]] for i in bits(forced)])
            clauses.extend([[-L[i]] for i in bits(ALL^possible)])
        if len(du)<=256:
            choices=[]
            for um,wm in zip(du,dw):
                v=pool.id(); choices.append(v)
                clauses.extend([[-v,u[i]] for i in bits(um)])
                clauses.extend([[-v,w[i]] for i in bits(wm)])
            clauses.append(choices)
    for e,f,k in pairs:
        if e<f:
            clauses.extend([[-shores[e][k][i],-shores[f][k][i]] for i in V])

    def cutclause(u,w):
        if any(H[i]&w for i in bits(u)): return None
        return [arc[i,j] for i in bits(u) for j in bits(F[i]&w)]
    # Necessary role cuts, including deletion of any two cover vertices.
    roles={mask(i for i in V if out[i]==3), mask(i for i in V if inc[i]==3)}
    roleclauses=set()
    for s in sep[14:]:
        r=ALL^s
        for X in roles:
            for u in (X&r,~X&r):
                if u and u!=r:
                    cl=cutclause(u,r^u)
                    if cl is not None: roleclauses.add(tuple(cl))
    clauses.extend(sorted(roleclauses))
    rounds=0; lazy=0
    with Solver(name='g4',bootstrap_with=clauses) as sol:
        while True:
            sol.conf_budget(18000)
            sat=sol.solve_limited()
            if sat is None: return 'unresolved',rounds,lazy
            if not sat: return 'UNSAT',rounds,lazy
            rounds+=1
            model=set(sol.get_model())
            G=H[:]
            for (i,j),v in arc.items():
                if v in model: G[i]|=1<<j
            Gi=transpose(G)
            assert [r.bit_count() for r in G]==out and [r.bit_count() for r in Gi]==inc
            missing=set()
            for s in sep:
                alive=ALL^s; root=next(bits(alive))
                r=reach(G,root,alive)
                if r!=alive: missing.add(tuple(cutclause(r,alive^r)))
                r=reach(Gi,root,alive)
                if r!=alive: missing.add(tuple(cutclause(alive^r,r)))
            if missing:
                for cl in sorted(missing): sol.add_clause(cl)
                lazy+=len(missing); continue
            cert=[]
            for x in V:
                for y in bits(G[x]):
                    G[x]^=1<<y
                    for s in sep[14:]:
                        if s&((1<<x)|(1<<y)): continue
                        u=reach(G,x,ALL^s)
                        if not u&(1<<y): break
                    else: raise AssertionError(('noncritical',x,y))
                    G[x]^=1<<y; w=ALL^s^u
                    assert [(i,j) for i in bits(u) for j in bits(G[i]&w)]==[(x,y)]
                    cert.append([x,y,u,s,w])
            assert all(d!=3 or f!=3 for d,f in zip(out,inc))
            print("COUNTEREXAMPLE arcs and cuts [tail,head,U,S,W masks]",cert,
                  "all",len(sep),"deletion sets strongly connected",flush=True)
            return 'verified',rounds,lazy

results=defaultdict(Counter); pending=[]
for n,(p,idx,data) in enumerate(instances,1):
    status,r,l=search(data)
    results[tuple(p)][status,r,l]+=1
    if status=='unresolved': pending.append((p,idx))
    if n%10==0 or status=='verified':
        print("processed",n,"counts",[(p,dict(c)) for p,c in results.items()],flush=True)
print("histograms (status, relaxed models, lazy cut clauses)",[(p,dict(c)) for p,c in results.items()])
print("UNRESOLVED (not exclusions)",pending)
```
