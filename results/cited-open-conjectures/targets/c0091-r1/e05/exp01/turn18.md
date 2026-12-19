```python
import base64, zlib, itertools as I, time
from collections import Counter
import networkx as nx
import numpy as np
from pysat.solvers import Solver

packed=r'''c-lo*VRPHY4*ae^g(HvZkvX|1O3qMywtAEmhe})Z#!fT#OzQvsb^%iTl87Yk04x>@*#EU!AIGp-|7`HjKijYhzvs~TRd_2UpI70%q;OuXUt!Y?ySUBC!{*bt@p;v~kCM-^mR0z5jLxsR@Vaqk@jeC|@7n2ZE&GNRx!cI9dy5a!IKDWJt(;eJ*oFKYg7_0WyceAE4!_>YLHw3>PcN>`tMHmT{x`my#=MGe^nCJZa0ufq93^iNMwjEUak-(N;_|d-XiwvYMu+ikHk#tm%cw^Fq4E=d!SR$G9k;K@gel;Pt(^6W%S&c5j4mdNuFVsFh22Yqu(}YB>xz!U%h--tEpV7G?#w?EI_r`8<@^Mf1Hy2M#4qE9Uiw!zGEv1PL`{@I<lNMTT;<jKgkNhqivv*pDj}cfVe-dDm<`Zz`J7}>bn5gI)+gbw4<vq)8|XPpi+Eler^N*Jf%hNk*e8Xc&BwJ~88+jlg3(2eKIx0Ys}Pe~KAI}@xcyQdoW-}JN2%~@EZ<#|7=2y%F5sO@Jh8{SLm&G<KQV0E{G3ld@KBiGw6H3Uhq9XPe40yK9&7trXMUyYC%O7m@HL`D5_+FI830H?uxi>qZ7R(uvT`hMCzCw{eHakKjxl6OBw}5@<8I#Az6Lo}fS5O4!e^iMv!fh(mpl+e!mti}olDBsJU9<TV|WG1*--A<0EPqxQ>A}F_JMT*v!4N!m5=yov{QL>LheV=m`=5VSt)Q)!Tf<j5{)(;8@shm*ZJ3_+{?s5BK8JN<WrK7ulLSt?2-=oZ<&0GY7NrtE%q&A7qbR-((<}PnRyq7nyl%aXEZwj`daw0+}ENvfL20Uohu?81|*k|D8QYFi-cBjd3Q09p6Y1uGsVE#pgqmkF{Iz*3P$*~0&?%NdUz8661GCb!2TBO_foM@M)D$A)`&vn!Z1;TC?2&s*+Z*eG8334<fV9z$aSmz^v0?dqYv&;>xt!yLm7}jYDKpAf&_k-Npj`P>;y9<$XL+Id#yq~Is?!Zw%wixBf}%uk*mbo#`LTY6qJBqh9v~AAxtQF`RUf_MwM_Y<whpURqo|)@G}t)Eue%?LOO*4H8Ap*&yCe5lsmc0Q6|kFEXy-st*n_rrA4NrUNq}KD641{pYmg+?L>W%b8qU4OSfdxOdD`d<th$6$+EShmnl|$Z^10$+m^dVq0$<ivv0LvZ$)xM{sZ%m`6u+FS89nWmbS{JASAu6E`QEa=rq*9{MDI|_siYI#*4MMgqY|^DT(e>x@kKnnY8c}5#L)0j7`;ifs_MTu#re**lmO|N7zv0W%6{HHKT7KfhwzT44F-rom}MRTRfS&OUS``IR9uIbp-AAu)Hfj8qsbhGl)!}oQ&zwI1A4>l(f80)SJ0KA>Fvkm^e>4jX}e26&VNXx!rQ&7a$Y$9)+n>nCARV#OiXLtJmd!{HT%_PSmKrQth4))-1WxJl?=W0zwtv70}?^%<}0KZ$Nz5#<UivK*lMf(U62Tn({Btf-=b*Bcs2dE3Q&S?~@fd7t?4EPerxUc;YgEV%FTz95~(eoKQiFSoUZjV*$z8EE?kFKP^J<gW(zy(R7XBnl=~)#ywSvKSaY!OyFb*%o1g7JCs>*V3X8F<#5=!TWeeT#D2*O<W=mE@j<>ZV<tI5Nq$3*oK2{paR^q;9AxE$FDgg1c3Z0|zI5O&ky^xX%B-A;Y1fw@E-TNR94WoEBDE`fl&oHotOgT?3wEP#kPH=fQvgt#o7n_;{R;1=S?R?Vkwnt7WS9X|zszFJPPDD`f<G0Tt(94qm%>$tfmG}R&UpL+^>j8T<oX3SYJ;`uvn=P}ODP;Cs>p?;)Uw(D2toNICS0{x`rlC-UOG9Qxic#A;kQbZjQvgd!|0WLA&<(4I$y2R;)Id+6;i0ET+)Ml<6@f!+sHVHbt9|tzes?iQ_2T=S9`8JkcZf*5=qHYCo455B%qKfUtOMWTAq}Y-fqM_#^+r~lsMJW0|xh(Wm@vmKTti!g9hMg)ZQFNBX^&!*1i}lk9du3=rTV*H>~qQ)^4bjp(98MAjGqB7nvV;CXm%LjM1e>9aG{RwPtIj*Xf}RGMU*}l3c50d$Kc5bja>dI9^Q^ZfgiHMwIHsC3B{35i0fKiB9`@J?PzSSKuz#hz{66sgaBtD%+aY8`tjs)`dw$NCRoN8~7fL_-_Kr`Dh+4=*=$A>%u#}jF2NO{%8bw5^Lj-*LmJS*b>}i_cY7+D}^i9qzUgL#Ew@h!;&)0FN@AExXRLU?SBmxY9(u>Qa$L7Fxo?1I=9X_GfkK=h2AC+COjWRn_z@6U&9P}3sw0ailM6FEN$IAu`*sA{p5;fb(CcfL}|$%RFj$VK}#E$HqcRqR<<Pww}i7UD#n^8j8CTB;I_CB<+I$lA;y4O&2qZeK(hu4s7_%Pe5inYS#TR+_KiEI36s;+gz$C)7I0%g&`y}s+@j`R^0HCx9AdFvgAkBeC)?I8j)Hr#GZ>IUnkj-UNQ+LfN=@4I*iN)_QJfo31O8s(?scXPU8ayf$xNJ(bceId4q(x<w`q#oOp3IIZp(dfu7^uUR2TKo6$QJ|Ew&baDV_36!+<Zh6w;2FF4RpBa7-38I{<^mFZ{ypcf{hRXI#2-cT3$ReV9{CTcOGZmDA(~OAcyIK&-kg>JHU0KLqiPf$Ern*{?LyE_NFfbdI`xVm|$hb<MPA>P}-=K>R<;Yun-'''
names=zlib.decompress(base64.b85decode(packed)).decode().splitlines()
names+=r'''MWqG_cACIGC??H?S? Mw`@?c??w`ACB?B?? Mw`?_cACP@@_B??K? MWqG_cACQGC??H?K? MwoG__aCGG?`?o?S? Mw`@?cOCGW@_?o?K? Mw`?_caCOW@_?G?C_ MWqG?cOCIGCO?o?K? Mw`@?cO?g`@_B??S? MW`G_cACM?CCB??S? MWqG__ACIGCC?o?S? Mw`@?cO?w_?DB?B?? MW`G_caCU?@_?G?C_ MW`G_cACU?CCB??K? Mw`?__aCGW@_?o?S? MW`H?cOCM?@_?o?K? MW`H?cO?m?ACB??S? Mw`?_CaCGa@_B??S? Mw`?_c_CGW@_?g?S? MOrG__ACJ?CC?o?S? MW`G__aCM?@_?o?S? MWoH?cOCKGG_?o?K? MHoC?cK@M?COCO@C? MwoH?_P@?c?a?o?K? MWoG__aCKGG_?o?S? MW`G_c_CM?@_?g?S? Mwo@?_P@Gc@_@C?o? MW`G_CaCM?AGB??S? MhOL?IGC?__g?o?K? MhOD?MGC?_`_@O?K? MOrG_c?CJ?CC?g?S? MwoH?_Q@?a?a?o?K? MWq?_cACQGCCB??K? MH@K?EGBM?COCOCO? MWq@?cOCIG@_?o?K? MOpH?cOCKGK??o?K? MgOL?GoCKOAA@O?o? Mw?KOGoCIGAAAO?o? M?qL?_OCZ?G_GG?o? MP@K?aGBJ?GOCO?o? Mh?L?_GBK@G_CO?o?
O^OC?O??GP?d@C@C?W?E? O^OC?C??GP?dAO@C?a?E? O^?CQ???GP?dAO@C?a?E? O^OC?C?@GP?`AO@C?W?@G O^OC?O?@GP?`@C?o?W?@G'''.split()

def patterns(t,s=()):
    if len(s)==2*t:
        yield s;return
    for a in range(min(4,max(s,default=-1)+2)):
        if len(s)<t or a!=s[len(s)-t]:yield from patterns(t,s+(a,))
def canon(s):
    d={};return tuple(d.setdefault(a,len(d)) for a in s)
def clauses(g,q,ports=()):
    n=len(g);H=g.copy()
    for i,u in enumerate(ports):H.add_edge(u,n+i)
    C=[];bad=[t for t in I.product(range(q),repeat=3) if len(set(t))!=2]
    X=lambda u,a:1+q*u+a
    for v in H:
        C.append([X(v,a) for a in range(q)])
        C.extend([-X(v,a),-X(v,b)] for a,b in I.combinations(range(q),2))
        if v<n:
            assert len(H[v])==3
            C.extend([-X(u,a) for u,a in zip(H[v],t)] for t in bad)
    for u,v in H.edges():C.extend([-X(u,a),-X(v,a)] for a in range(q))
    return C
P=list(patterns(4));ix={p:i for i,p in enumerate(P)};orders=list(I.permutations(range(4)))
pm=np.array([[ix[canon(tuple(p[i] for i in r)+tuple(p[i+4] for i in r))] for p in P] for r in orders])
A=[];plant=[];can3=[];G=[nx.from_graph6_bytes(s.encode()) for s in names]
for g in G:
    n=len(g);pt=range(n-4,n)
    for q in (3,4,5):
        with Solver(name='g4',bootstrap_with=clauses(g,q,pt)) as s:
            if q==3:can3.append(s.solve())
            if q==4:A.append(np.array([s.solve(assumptions=[1+4*(n-4+j)+x for j,x in enumerate(p)]) for p in P],np.uint8))
            if q==5:plant.append(s.solve(assumptions=[1+5*(n-4+j)+x for j,x in enumerate((0,0,0,0,1,2,3,4))]))
A=np.array(A);mins=[];orig=[];reps=[]
for i in np.argsort(A.sum(1),kind='stable'):
    orb={int.from_bytes(b,'little'):j for j,b in enumerate(np.packbits(A[i][pm],axis=1,bitorder='little'))}
    r=next(iter(orb))
    if any((m&r)==m for m in mins):continue
    mins.extend(orb);orig.extend((i,j) for j in orb.values());reps.append(i)
assert len(mins)==7116 and len(reps)==419
mono=np.array([len(set(p[:4]))==1 for p in P])
print("five-plantable representatives by (open three-feasible, admits four-colour mono pattern)",
      sorted(Counter((can3[i],bool(A[i,mono].any())) for i in reps if plant[i]).items()),flush=True)

# Every locally four-feasible two-pole contains the expansion of a single
# internal colouring. Enumerate these primitive (own,extra-forbidden) templates
# rather than assuming that a bounded two-pole census exhausts all order sizes.
pairs=list(I.permutations(range(4),2));images=[];seen=set()
for a,b,u,v in patterns(2):
    Q=frozenset(canon((a,b,x,y)) for x in set(range(4))-{a,u} for y in set(range(4))-{b,v})
    if Q in seen:continue
    seen.add(Q)
    op=[]
    for p in P:
        ids={ix[canon((y,)+p[1:4]+(e,)+p[5:])]
             for y,e in pairs if canon((p[4],y,p[0],e)) in Q}
        op.append(sum(1<<j for j in ids))
    lookup=[]
    for k in range(0,len(P),8):
        tab=[0]
        for x in op[k:k+8]:tab.extend([y|x for y in tab])
        lookup.append(tab)
    vals={}
    for m in mins:
        y=0
        for h,t in zip(m.to_bytes(109,'little'),lookup):y|=t[h]
        vals.setdefault(y,m)
    fails=[y for y in vals if not any((y&h)==h for h in mins)]
    images.append((Q,vals,fails))
    print("two-pole template",(a,b,u,v),"distinct images",len(vals),
          "images missing all 7116 basis relations",len(fails),flush=True)
    if fails:
        y=min(fails,key=int.bit_count);i,j=orig[mins.index(vals[y])]
        print("smallest missing image",y.bit_count(),"precursor",names[i],orders[j],flush=True)

# Seek a sharp planted example, separating failure of the original boundary
# pattern from failure of an actual four-colouring. Optimise the number of
# monochromatic sites by trying their subsets on the full assembled graph.
def assemble(i,twist):
    g=G[i];n=len(g);H=nx.Graph();pts=[]
    for v in range(5):
        H.add_nodes_from(range(v*n,(v+1)*n))
        H.add_edges_from((v*n+a,v*n+b) for a,b in g.edges())
        r=orders[(twist*(1+v*v))%24]
        pts.append(dict(zip((u for u in range(5) if u!=v),(v*n+n-4+j for j in r))))
    for u,v in I.combinations(range(5),2):H.add_edge(pts[u][v],pts[v][u])
    assert nx.is_connected(H) and all(len(H[v])==3 for v in H)
    return H,pts

def decode(s,H,q):
    model=set(s.get_model())
    c=[next(a for a in range(q) if 1+v*q+a in model) for v in range(len(H))]
    assert all(c[u]!=c[v] for u,v in H.edges()) and all(len({c[u] for u in H[v]})==2 for v in H)
    return c

best=None;hist=Counter()
pool=sorted((i for i in reps if plant[i]),key=lambda i:(can3[i],sum(A[i,mono]),len(G[i]),names[i]))
for i in pool:
    for twist in (0,1,5):
        H,pts=assemble(i,twist)
        with Solver(name='g4',bootstrap_with=clauses(H,3)) as s:
            sharp=not s.solve()
        if not sharp:
            hist['three']+=1;continue
        vs=[[p[u] for u in p] for p in pts];svar=[4*len(H)+1+j for j in range(5)]
        with Solver(name='g4',bootstrap_with=clauses(H,4)) as s:
            for j,L in enumerate(vs):
                for v in L[1:]:
                    for a in range(4):s.add_clause([-svar[j],-(1+4*L[0]+a),1+4*v+a])
            found=False
            for split in range(6):
                for mono_sites in I.combinations(range(5),5-split):
                    if s.solve(assumptions=[svar[j] for j in mono_sites]):
                        found=True;four=decode(s,H,4);break
                if found:break
            assert found
        hist[split]+=1
        score=(split,-len(H))
        if best is None or score>best[0]:
            with Solver(name='g4',bootstrap_with=clauses(H,5)) as s:
                assert s.solve(assumptions=[1+5*v+j for j,L in enumerate(vs) for v in L])
                five=decode(s,H,5)
            n=len(G[i]);fmt=lambda c:' '.join(''.join(map(str,c[k*n:(k+1)*n])) for k in range(5))
            best=(score,names[i],twist,list(G[i].edges()),
                  [[v-k*n for v in L] for k,L in enumerate(vs)],fmt(five),fmt(four))
print("sharp planting tests (three-feasible or minimum number of split sites)",dict(hist),flush=True)
print("strongest sharp control (score, graph6, twist, fragment edges, ports, five, four)",best,flush=True)
```
