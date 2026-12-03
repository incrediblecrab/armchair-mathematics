```python
import base64, itertools as it, time, zlib
from collections import Counter
from functools import lru_cache
import networkx as nx
import numpy as np
from pysat.solvers import Solver

# Lift the 55 minimal double-expansion blocks back to concrete nonbare
# fragments. Retest the 178,766 layouts missed by the fixed matching without
# imposing ANY low-port restrictions. Keep a checkable negative if one occurs.
start=time.monotonic()
blob=r"""c-mc1O|Hfu2&6H_rD>Y3Jp>Dvo`Q7gF<g4|d7!oJ_aGxb0^$&vq<z8!phtk;=(TS?B}KfEEK}tY!(FX&vE3MN6wYk8@8b)0mT4*>w6<PoBeP=h-=1%`;jNqg=%tGS<q@;nH^jpsvRZcH#UqOPr`mn9cLN0%Lhx2^IlZ?UKWo`7*erb|{OH(Sh3uGn2m8U)_GR_UE^b-uz8wFrZtnS4Xx=!>0kP>uEld_Ji@n9hRettp!ERoC*<Z2t4E`41?Gd60bcOdi-ETn7=+_13lq2VWaWBdZm3Yt{D~Bi5C>ArMs}}05Hz;bYm-+RIu6NBb5)MT=4ip@vn9qCB6GczKiSs-yi;ATE=B1isw-~I`cuXXn&!w0jeaUKj$@)(qnoMu$$iOxhv2)o`H5sC(p6(20CBXc(%b&5xGfVLY8rL)!"""
b=zlib.decompress(base64.b85decode(blob))
target=[int.from_bytes(b[i:i+16],"little") for i in range(0,len(b),16)]
assert len(target)==55
prefix=r"""c-nnh+mhS35q;NJ=m%28n`Z2%21v;uMNc5F9=NWpT5vLUDcL-@k`KtYr!N2{avJkuj~aJ$_vzCO{%v3Ei(U6W{_n*G_kHxYGr)0#V8XuH*E?^)O;PIoEBu5GdTc3nqwS~b$%fy<X!g(h61(<Ohl0t2ffnYU_>b9_<^GUws&_AES)el)1Eco==PGvoZ2aSZIT#=3a_94SeZwu3`Cj#I#3tI^G#zDkFR8CP8f$F`eCXjzKXljE+3~N{k@!x|2ChHxVkTou=L`+1Rq0{9V#R~ECp)O;J>cLMT-jS$8GZ#XQ)*J40j3v!bM|6d@Rnw%RB5quf09!9EOc4EvoIRpw=h5$I+*clYSGTJ3_$SCxBIfDLAj<1=j$f`nGb&9h4Oq)G+(CWup7>}9oi&bP_z0~KKwfHZt*zrnpyxKP8M2hDR-{@>)gHVOFCWp6OV6tcYU+w4E}h9(1m?j;1a5My;hZ7tH~Xoue*0$XJ_{cM?4{WOQ}j5_MvZ&p7pEqhHqX|aG^@8>|RJo0FRzK2b#b6przWK{`-AOCcg2DhAdB!)+$7x*PLOz{^(5aaX%HiCF;L}Fd67^s0~-bj3?Hr-cs#`zQ;*CI%1i@qG~sOLD%^jZUdS)E>vw-Znix(dn@_8+yxwUagHpaVz^lM!|NWvc{Gv1f)S;G?-`qhv!KMpOL~hp71hFSHNh1zNG9!_Kan-y$ckYw)AtZ>#=;-uGi0dV`{TZBGDgyDC)c}`tId}ARcHfv-sl7-BqwMdy{x2bauZ()-*2-!{rxY2&iF^Q?Sg9#0buaAKDge5HXWL#d#~m~fCWzmv$M3x&Z5nBM{zo(KWcQq{%>~f=ujid1$`B1e(vRz1bX9uF`@f)ag*)iwdnv+XIl<;<Sp5hq?1QeLdZXnDItiKDr%PrKv9w2Fo3#X=ly50woFSYwslIjWnsn+ZS>{$Yc$#Z^?m1pe`Hfr=nP(&35Y;O9A<DBg}WKGdXzh&uClX!gbBk7oQ$|!wh8s|8$0Zqv&H~v)O>@Zm^1n57}!re`{^gzn*{%Nc<3RJEiX|^1KcJ75N_oUzCWP*!$EAfRzgBgu^+9o$@VSoyFfF8e(c@?-os!lLb5ogCgtd`cps{cf>BMLyjeNZu~e@F9XEzJ7em~ev2Y=uZZhPJu_-&M%#Vs75kV1*fZ{QNqQNV<A%52!+3&x|{vG<0*a|wGCsiHkq(#1|5<Khp`o(I{%nMa2ebJbKY(XxJwV+6I&LxoVqD8rR6JY^RMG*RcL8F`C6?b6b335&O`7ql3hAJnsXHa_lRb+tpz&;lkS_w(TP;zHU#0?T#2;mC2_EWZ{Y(5xNsixPc(vpxDC^Gedh$iYZ23}2E<+p<_*|KA}GelzX(jt2Qv<4^Y5yuvVY8Up*eE!k1h@-Cs^*w_CgC>Gheg=OLuG2eOYaRk#?d1}qO0GXn9g!@?J)F8_H*%yKw9{^eS1Yt7*HWy5XZbFi$~{J^f}Y!2>ukD&lnT+t&^Kp-^JpZQCWM|pX(z@G25*=(s!WbjX9z49&XBb@$wM}S%M2nvams=!LtZSo2kHK^z}!2j=Cx1p;vxFILF$C}jx6Hy2Q8AJNZdiRx*{iXZv<pTq+4o}WG}wMkck{MkdZM*<;2V0bs^XzP}(Dvh)fKRfsvH#FVS6Xs)Ifi=a6#Igo4GELN*KBkWXC96%mubxsBXx)wRlYZMI!Wa{;DRo?xwEH&`+1nq!LI^{}0_*^a$)lnL+MSyYwBtC5V1IRa(|4;%s0=<>h;PVNd<#B<<^>@KAG(J*k{hVad>`ECRsOv`!(;x<GDTQZ;t+#E4I*F^r<!<7z6-0(@R{ZWu;1Kfl6mDx^BT4(%%neYp4#Kg*lm1`r=<Ob)iuNI>Vg%E?zz^QlUMk=*Gp2rx*O$5@OEa8V(0vk!LsSw&qyb-Z(B;MFF4<JPj!+`M}88T1*_^VP9tj}uNmEtyMCy8G!Ae)pXm5Rj{v;m|PF36w`u;0^$+}<%kE<4xs0bMHcO;y4l)*kJ4_EPOAw%aQ62djxIIQU5ri;6?0AemV$EJAH5#PnWq{*#%-i?)(x;oehnfT=^CSIF+1^gW8JqrSWD4Rc`RVgrRG_Ri{oz;7q1GHAf&v&y1Mj>czq{Sn}wLZi!fe5QIQi2;`~5Qo9bV!%z=V+<+?mX2>T*jU?9#Z7*vWQ9_>Thek-tST<J#v^dgH4G!^lqN0JB=j-Dcnk}`VWCajR7p<{f+}iD4DU#wrYTaAgdRn{sbVOiNJIP|=d>}ER-|0(no{KuuF0cUSj*v2L$^W~>ysiCZmA3uxD135WdH^i42Sbx>|-S;R{htbX<?3kjFOg;6^=ogv{{Xe)GhX*G-rlyOwc55%V;B2A*nSi{XNb}HQoAySum(NT<z%5SV$d_5q=-R5rrj27*NwDS>gK?D|N+(()a^WMW#xmZ$_YN#c!5gdKFWb7TZl1`AvVYI^Lk`V}u%vM5vq;Z!j`UN7a2yId4eS+UU-?rgB}HC}Vw_qj-cbLg)*dY_5e1pzOJvSzXBapT+l=N(R$LW*tNT(|xrlrdfJ9mNHAF&QfM)NqAv#f00HWspWI5l2dJsqUu9!P3nUP@02TfM%#GB<cAn_@Xl^wA2WJ=hVs67a@>J7PeDzarrxertAhn~x-Jk!yhvSyAA6kG8!5l@NVR;&rKobvhxw@@)3w=lC9;JFV;8xg4dThfDUAej(#VxG9&@jJ%e^++C4P1S%(9sXWt$px{lfx3Xb$xJW0#6QC!45@UYz_XBh?;y8nuwv$R6IUhBJuoVAhN-d?GDyHl|3MMcs}Z^X6=Pu2Q76fYMjE3CDZmXjiII1l%tYJ)~YVwx(nFC8os5%v!MSA5HTl=7xDAXO6WhP1*wvG^`>aT}^tZ(wZpr$lX)5LJ-$Q3zr<Yi#hPRTPiRL#gn%$n)1^JE&9}lEsPagL8XMUDkCj~6<JBn;8zPvR*hZ?%#{WzBry|t7C!T?f0gYYi!f9!aezdK5TEgwHxx;bKtZa+YtkacOoxjbs_=*te)?#E{2<8#t_#_>=+hTSHDZol-XX6v1gigLM$g8jxZOdO*4bH_%u@@4HuCxIr(jr%)IjP5&mXjKDT7!a1`^;>i3EpO$xvI!9g)WIj)@3gqT^A24l|a*4F2IIn3QV&QgL;r2#S=8;cUoMup3c7@x5A+9_~SnxDf?4uE4PAwQL!N9A%O>Te=&DC$u?3cW%32eVbCcTvL->rBqj0N=8i0f%;>nb6n~LDr+wu7D3cRx`W06|KOu!r(3ETff$_Yu1mNnvkO((g)kv+&!hhl!XyB1BjpZ6xu--sdMUt4or?5OZblYrz#ueEkivzWT3w(}7ihMF^$<va6C{9v>-ou9a#Erv%aj*-rSj%pTLa2!{8GWY#JYQq8`k+zMSj#lzS-d5Y6xIV5aUwCT5wtj<wh#Lk$g^kLmq%MF)ipI(#hzdTtrc%^7To=%K_r%GU6)La)a}?BS))^pvu<$s?}FGsV3g1mp^?_ksnko$eF69cZ4FJ`Thdn%-l|JgMXoONbZ>%({S8KN_tSMY&<pL9@v@wBgW9=YNtiM0$Z#m+^kjP*OD)jxTcj#9P#~YfG&mmSbn%aU~ayxdCpB!h}|uL{9fG9#M&bb8@eJbw<eMb0BBnnBAvaPoF>+uluF64&(8k<t`a%7d=jH|=8_dSE~86wycCo_Xu2oyJzS))Db-o}SY~(-#}RdIM4cZ&2I&_5WXLHedMV{c*-T6MkXl&`s@_Catw;|Kj}Fj3W{XX>rBpsWlf!A^d)6sXDWUVSRNj`VI<9bw580|XR$NB8CA>Npg!Gd2e5G^);r0|3bJfI^I>+OqbF=xi(BL2y64y!kr%4YhZV6mZzfhR2(`&5OlyRX=u;eP%TCloVVFd%Rg2w>AZHaiy_wq{~+tLftS!~ZsrGL|{QM)m=#OEivh7s<N^IjaWD}KL1#U`RAbNs>}*Azb^h$X6#o&%lp{XTu3p|w=pf&h<d7N>pf;#UbdzRr9p)6(Rpt5P_gdk;MV+C4lf;`oIiqc<Lt{2$qT3URrnI}f3cQ*kRMoVrv6%Qn^j2cLvR)c"""
refs=[(g,int(v),int(k)) for g,v,k in (l.split() for l in zlib.decompress(base64.b85decode(prefix)).decode().splitlines())]
assert len(refs)==497
perms=list(it.permutations(range(3)))
rec=[(a,b,d) for a,b,d in it.product(range(4),range(4),range(2)) if a!=b and (3 not in (a,b) or d)]
ri={r:i for i,r in enumerate(rec)}
def flip(c):return c^1 if c<2 else c
@lru_cache(None)
def mates(m,sign=0):
    out=0
    for i,(a,b,d) in enumerate(rec):
        if not (m>>i)&1:continue
        for j,(x,y,e) in enumerate(rec):
            if (x,y)==((flip(b),flip(a)) if sign else (b,a)) and d+e-(a==3)-(b==3)<=1:out|=1<<j
    return out
@lru_cache(None)
def piece(g,v):
    G=nx.from_graph6_bytes(g.encode());p=tuple(sorted(G[v]));G.remove_node(v)
    return G,p
@lru_cache(None)
def sig(g,v):
    G,p=piece(g,v);vs=list(G);dist=dict(nx.all_pairs_shortest_path_length(G))
    ball={(x,r):sum(1<<j for j,y in enumerate(vs) if dist[x][y]<=r) for x in vs for r in range(4)}
    order=[];done=0
    while len(order)<len(vs):
        x=max((x for x in vs if x not in order),key=lambda x:tuple((ball[x,r]&done).bit_count() for r in (1,2,3)))
        order.append(x);done|=ball[x,0]
    ms=[0]*4;cs={};rows=set()
    def f(i):
        if i==len(vs):
            rows.add(tuple((cs[x],0 if cs[x]==2 else 1 if ball[x,1]&ms[2] else 2,
                           0 if cs[x]==3 else 1 if ball[x,1]&ms[3] else 2 if ball[x,2]&ms[3] else 3) for x in p))
            return
        x=order[i];b=ball[x,0]
        for c,r in enumerate((1,1,2,3)):
            if ms[c]&ball[x,r]:continue
            cs[x]=c;ms[c]^=b;f(i+1);ms[c]^=b
    f(0);return rows
def oriented(i):
    g,v,k=refs[i];a,b,c=perms[k]
    return ((r[a],r[b],r[c]) for r in sig(g,v))
def low(i):
    m=[0]*8
    for (a,_,da),(b,_,db),(s,c,d) in oriented(i):
        if a or b>1:continue
        clean=(da>1)+2*(db>1)
        for t in range(4):
            if t==s or (t==2 and c<2) or (t==3 and d<3):continue
            flag=(t==3 or d<=1)
            for req in range(4):
                if not req&~clean:m[4*b+req]|=1<<ri[s,t,int(flag)]
    return m
Q=np.array([low(i) for i in range(1,len(refs))],dtype=np.uint32)
want={t:i for i,t in enumerate(target)};lifts=[None]*55
for i,a in enumerate(Q):
    cols=[]
    for code in range(8):
        x,u,v=code&1,(code>>1)&1,code>>2
        for c in range(16):
            cols.append((Q[:,4*(u^v)+(c>>2)]&mates(int(a[4*x+(c&3)]),u))!=0)
    for j,row in enumerate(np.packbits(np.column_stack(cols),axis=1,bitorder="little")):
        k=want.get(int.from_bytes(row.tobytes(),"little"))
        if k is not None and lifts[k] is None:lifts[k]=(i+1,j+1)
assert all(lifts) and len(set(lifts))==55
print("Exact concrete nonbare lifts for all 55 minimal block tables:",lifts,flush=True)

# Recover the failed restricted layouts by grouping the 2^19 witnesses.
# Counts here must reproduce the earlier independent C++ enumeration.
z=np.arange(1024)
state=[]
for v in range(5):
    def ports(m):return (m>>((v-1)%5))&1,(m>>v)&1,(m>>(5+(v-2)%5))&1,(m>>(5+v))&1
    a,b,c,d=ports(z[::2]);a=1-a;c=1-c
    p,q,r,s=ports(z)
    state.append((16*((a^b)+2*(a^c)+4*(a^d))[:,None]+(1-p+2*q+4*(1-r)+8*s)[None,:]).ravel())
states=np.stack(state,axis=1).astype(np.uint8)
from tempfile import TemporaryDirectory
from pathlib import Path
import subprocess
src=r'''
#include <bits/stdc++.h>
using namespace std;using U=uint64_t;
struct W{unsigned char a,b,c,d,e;};
int main(){
 U mask[128];for(U &m:mask)cin>>m;cin.get();vector<W>w(1<<19);cin.read((char*)w.data(),w.size()*5);
 vector<int> live[55];for(int i=0;i<int(w.size());i++)for(U s=mask[w[i].a];s;s&=s-1)live[__builtin_ctzll(s)].push_back(i);
 U full=(1ULL<<55)-1;for(int a=0;a<55;a++)for(int b=0;b<55;b++){
 U rel[128][128][2]={};for(int i:live[a]){auto r=w[i];if(mask[r.b]>>b&1)rel[r.c][r.d][r.e/64]|=1ULL<<(r.e%64);}
 U ends[128][55]={};for(int c=0;c<128;c++)for(int d=0;d<128;d++){
 U e=0;for(int j=0;j<2&&e!=full;j++)for(U q=rel[c][d][j];q&&e!=full;q&=q-1)e|=mask[64*j+__builtin_ctzll(q)];
 if(e)for(U h=mask[d];h;h&=h-1)ends[c][__builtin_ctzll(h)]|=e;}
 U result[55][55]={};for(int c=0;c<128;c++)for(U h=mask[c];h;h&=h-1){auto r=result[__builtin_ctzll(h)];for(int j=0;j<55;j++)r[j]|=ends[c][j];}
 for(int c=0;c<55;c++)for(int d=0;d<55;d++)for(U x=full^result[c][d];x;x&=x-1){
 unsigned char rr[]={(unsigned char)a,(unsigned char)b,(unsigned char)c,(unsigned char)d,(unsigned char)__builtin_ctzll(x)};
 cout.write((const char*)rr,5);}
 }}
'''
with TemporaryDirectory(dir=".") as name:
    w=Path(name).resolve();(w/"count.cpp").write_text(src)
    subprocess.run(["g++","-O3","-std=c++17","-march=native",str(w/"count.cpp"),"-o",str(w/"count")],check=True)
    mask=[sum(((t>>k)&1)<<i for i,t in enumerate(target)) for k in range(128)]
    rr=subprocess.check_output([str(w/"count")],input=(" ".join(map(str,mask))+"\n").encode()+states.tobytes(),timeout=100)
arr=np.frombuffer(rr,dtype=np.uint8).reshape(-1,5)
assert len(arr)==178766
canon={}
for row in arr:
    r=tuple(map(int,row));q=min(r[i:]+r[:i] for i in range(5))
    canon[q]=canon.get(q,0)+1
rows=list(canon);A=np.array(rows,dtype=np.uint8);weights=np.array([canon[q] for q in rows])
assert all(canon[q]==len({q[i:]+q[:i] for i in range(5)}) for q in rows)
def asbits(a):return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")
where=[[asbits(A[:,j]==h) for h in range(55)] for j in range(5)]
print("Full-distance retest pool:",len(arr),"labelled layouts;",len(rows),"rotation classes",flush=True)

# Direct geometric clauses inside pieces with THREE exterior ghosts, shared
# actual endpoint colours, and the precise union-of-closed-balls join test.
P=nx.petersen_graph()
N=[[(v-1)%5,(v+1)%5,v+5] for v in range(5)]+[[5+(v-2)%5,5+(v+2)%5,v] for v in range(5)]
W=Solver(name="g4");nv=0
def var():
    global nv
    nv+=1;return nv
def one(S,ls,guard=()):
    S.add_clause([*guard,*ls])
    for a,b in it.combinations(ls,2):S.add_clause([*guard,-a,-b])
def color():
    ls=[var() for _ in range(4)];one(W,ls);return ls
C={(v,u):color() for v in range(10) for u in N[v]}
D={(v,u):var() for v in range(10) for u in N[v]}
for u,v in P.edges:W.add_clause([-D[u,v],-D[v,u],C[u,v][3],C[v,u][3]])
@lru_cache(None)
def geometry(h):
    g,v,k=refs[h];F,p=piece(g,v);pp=tuple(p[i] for i in perms[k])
    G=F.copy();G.add_edges_from((pp[i],-1-i) for i in range(3))
    return G,pp
@lru_cache(None)
def guard(v,h):
    G,p=geometry(h);sel=var()
    cs={p[i]:C[v,u] for i,u in enumerate(N[v])}
    cs.update({-1-i:C[u,v] for i,u in enumerate(N[v])})
    for x in G:
        if x not in cs:
            ls=[var() for _ in range(4)];cs[x]=ls;one(W,ls,[-sel])
    for x in G:
        for y,dist in nx.single_source_shortest_path_length(G,x,cutoff=3).items():
            if x<y:
                for i,r in enumerate((1,1,2,3)):
                    if dist<=r:W.add_clause([-sel,-cs[x][i],-cs[y][i]])
    for i,u in enumerate(N[v]):
        ds=[cs[x][3] for x in [p[i],*G[p[i]]]];d=D[v,u]
        W.add_clause([-sel,-d,*ds])
        for a in ds:W.add_clause([-sel,-a,d])
    return sel
for v in range(10):
    ls=[guard(v,h) for h in sorted({p[v//5] for p in lifts})]
    one(W,ls)

# Projection for the matching-product certificate. Other than advertising
# extra D's, this is a direct enumeration of valid local boundary records.
@lru_cache(None)
def arms(h):
    G,p=geometry(h);out=np.zeros((18,18),np.int32)
    adj=[G.has_edge(p[i],p[j]) for i,j in it.combinations(range(3),2)]
    for row in oriented(h):
        opts=[]
        for a,c,d in row:
            opts.append([(b,ri[a,b,e]) for b in range(4) if b!=a and not(b==2 and c<2) and not(b==3 and d<3)
                         for e in range(int(b==3 or d<=1),2)])
        for (x,a),(y,b),(z,c) in it.product(*opts):
            if x==y==3 and adj[0] or x==z==3 and adj[1] or y==z==3 and adj[2]:continue
            out[a,b]|=1<<c
    return out
for h in set(it.chain.from_iterable(lifts)):arms(h)
@lru_cache(maxsize=20000)
def blocktypes(a,b,c,d):
    return tuple(i for i,(h,k) in enumerate(lifts) if mates(int(arms(h)[a,b]))&int(arms(k)[c,d]))
@lru_cache(maxsize=5000)
def maskof(j,types):
    out=0
    for t in types:out|=where[j][t]
    return out
def full(q):
    H=nx.Graph();port={}
    for v in range(10):
        h=lifts[q[v%5]][v//5];G,p=geometry(h)
        H.add_nodes_from((v,x) for x in G if x>=0)
        H.add_edges_from(((v,x),(v,y)) for x,y in G.edges if min(x,y)>=0)
        port.update({(v,u):(v,p[i]) for i,u in enumerate(N[v])})
    H.add_edges_from((port[u,v],port[v,u]) for u,v in P.edges)
    H=nx.convert_node_labels_to_integers(H,ordering="sorted")
    assert nx.is_connected(H) and all(d==3 for _,d in H.degree())
    with Solver(name="m22",with_proof=False) as S:
        for x in H:
            one(S,[4*x+i+1 for i in range(4)])
            for y,d in nx.single_source_shortest_path_length(H,x,cutoff=3).items():
                if x<y:
                    for i,r in enumerate((1,1,2,3)):
                        if d<=r:S.add_clause([-4*x-i-1,-4*y-i-1])
        sat=S.solve()
        if sat:
            m=set(S.get_model());col=[next(i for i in range(4) if 4*x+i+1 in m) for x in H]
            assert all(col[x]!=col[y] or d>(1,1,2,3)[col[x]] for x in H for y,d in nx.single_source_shortest_path_length(H,x,cutoff=3).items() if x<y)
    return H,sat
remain=(1<<len(rows))-1;its=0;false_local=0
while remain and time.monotonic()-start<270:
    i=(remain&-remain).bit_length()-1;q=rows[i]
    if not W.solve(assumptions=[guard(v,lifts[q[v%5]][v//5]) for v in range(10)]):
        H,sat=full(q)
        print("Full-distance crosscheck",sat,"layout",q,"graph6",nx.to_graph6_bytes(H,header=False).decode().strip(),flush=True)
        if not sat:
            # Independently enumerable odd-cycle certificate for each maximal
            # pair is unnecessary if the unrestricted DRUP proof is retained.
            import hashlib
            cnf=[]
            for x in H:
                ls=[4*x+i+1 for i in range(4)];cnf.append(ls);cnf.extend([-a,-b] for a,b in it.combinations(ls,2))
                for y,d in nx.single_source_shortest_path_length(H,x,cutoff=3).items():
                    if x<y:cnf.extend([-4*x-i-1,-4*y-i-1] for i,r in enumerate((1,1,2,3)) if d<=r)
            with Solver(name="g4",bootstrap_with=cnf,with_proof=True) as ss:
                assert not ss.solve();proof="\n".join(ss.get_proof()).encode()
            print("CNF clauses",len(cnf),"DRUP zlib/base85:",base64.b85encode(zlib.compress(proof,9)).decode(),flush=True)
            break
        remain^=1<<i;false_local+=1;continue
    if not its:assert full(q)[1]
    m=set(W.get_model())
    recs={}
    for v in range(10):
        for u in N[v]:
            a=next(j for j,l in enumerate(C[v,u]) if l in m);b=next(j for j,l in enumerate(C[u,v]) if l in m)
            recs[v,u]=ri[a,b,int(D[v,u] in m)]
    # At both-low/low or low/C joins with no nearby D, one endpoint
    # may advertise an extra D. Try both orientations of each pentagon.
    for turn1,turn2 in it.product(range(2),repeat=2):
        rr=dict(recs)
        for v in range(10):
            u=N[v][turn1 if v<5 else turn2]
            a,b,d=rec[recs[v,u]];e=rec[recs[u,v]][2]
            if not d and not e:rr[v,u]=ri[a,b,1]
        typ=[blocktypes(rr[v,N[v][0]],rr[v,N[v][1]],rr[v+5,N[v+5][0]],rr[v+5,N[v+5][1]]) for v in range(5)]
        assert all(q[j] in t for j,t in enumerate(typ))
        for sh in range(5):
            covered=remain
            for j in range(5):covered&=maskof(j,typ[(j+sh)%5])
            remain^=covered
    its+=1
    if its in (1,100,1000,5000):
        print("witnesses",its,"remaining rotation classes",remain.bit_count(),"elapsed",round(time.monotonic()-start,1),flush=True)
left=sum(int(weights[i]) for i in range(len(rows)) if remain>>i&1)
print("All 55^5 concrete lifts:",55**5,"low-arm certified",55**5-len(arr),
      "additional unrestricted certificates",len(arr)-left,"unresolved",left,
      "matching-product witnesses",its,"false local negatives",false_local,"seconds",round(time.monotonic()-start,1))
```
