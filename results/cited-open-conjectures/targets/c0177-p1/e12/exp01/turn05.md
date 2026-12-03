```python
from pathlib import Path
import tempfile, subprocess, base64, zlib, itertools
import numpy as np
import networkx as nx
from pysat.solvers import Solver

gen=zlib.decompress(base64.b85decode(r"""c-n<l+j65g5PkPokl7jv6|%>8oZU%;*vEW<=fy=*TofDQ2p1AF*u?Yg+buzGQcmrQ+`4tQ&N<y?@>e0VeUl3(Obe~PDV=A&Kifu=Mip}7$mB(+Ly`#xc38i-;*C_rMhaLdq;?LOw{lw2)j~J5be^8lrr7I3J{_t<Ry9(4En#PKbYFdPG}9-0O6j`EwDZtS9K0a;oF#Rg9K#h|%%h|`vx)PoDso47xZhG7kEBbK5;a7+;YZiK@sf2LN72y@2w`Zy@}LRBBiP5@ZXuZUlz;F9#~&|_KaR)oL|s+dBUvSt?w+gK+$|u>B9yG~eNsGo07$YfV#4`?^e-(~l2(u(F;PXPt2#U+MIFL*3>-y{P=nj6`!%~3ZCKmE+Ab{E&Srq&qi6@uuV;rwZJ*L4E4{9uyE9>ZN;RZ%9ytBU`=G0cAqTjYC9;y9Ny&L|H}t2I5ugP_GDf<zs`idL><i7Glf4qmZmk@359fY5IkQuZQ^@JY)2^qdzzFH`i>x$Z5CcTe2n1*4r0ZqOfoOZZ<eHVNba@F^(=}kbnI&rwQb}T05n!`)r{!Dl_C7@bT5=h}D9eH6e5Q(%@JN*P2I;{1ogBQJF#8tJpI~V%l9HY6r5m$B`ZcS96Q2e&6-x8FyAQ;mNe2HHlE_dJQQ*3R9pZg*;)QiIEHe}I6wXQ46QMpt*vu^X-O8z9;S&w?Fd3h*o2_>-sjc*PO!++9Cbd_S(Tt)W08=jxWvS3STc2X8gup`V)2W4egZmvjkWXsaFxt?+3)xG<9^P_v#I|hf@-3XV=z2q@DTyC@b4z04{_)aRZ|hFC1SMm<U6NyN<0^TR54wNlDFgBGjOCCzO!8SFO>f9&sn`_KBmT(`sD4Zl>H%VI)xM!11n>)QoQao%K6>Q!RfRBxN>==(`XxLy!epR0Px{(<h@7lR*TFwAJyd&v2AkLxQzRai5Ym(o(>IbvSI)Yn$N2tgy?5Q524@Q60>+>pzr(nI@k}-|;U#`c6aR?nHeoU$Rilg;_QeZmw(p{%JwS*xRMnh<SGu6LG`OQbZt3m(jxOha&(A%hw&yOH47u^ZB<gJ9G_tC5QH%UZ2_0I{BBvBbl!AH6q0xNp#@>UoK_NUh`#twiZIVm_U?j7;mR}cEC%Cnl*>1`*-lY_;Jf>%M79bf1mT=*0uVJKt$APJgkeL!deooNszXo#|-y;VyCKvU;0fa8XTPq5JQ91VY_z-t%9ZZ9meBfz2!yZjKcp~32^Jl=J7JZ*>X1NDP2t!s{T3e&W6~M*BA0s%Mdz<QX5kqGLH<}Mf(8PMAY5&`DC<m+x9TR#SCyxf(mY{|)x~45**67pFG#QN48p&w1)=2*^!{sL#GRzKig2LX6fs#vamt7qJ=X`0f!@F?xeNS6{`gew&;g9QDo^M<skS1}cQOnY`rVKTG(Uq^o>a3X8fK<$dg4W5*Jfpdp?_xHR-}V$8FGSEooO>BI5~SuG+P#qt9Oa{CE{HgfwOI07R)$=DTd>lH&xwnd8-~hJr0#AY4Hn@cHc`Y{vQfzRviqGCG6pXFgqD7<i|xR1>F;{;5_VHH{D<qxuS?G7BboBbw+WJM)lpdIh5wzxuq0n4czf@a^I&=1-QqKM^T7xxcz)**K00+6ezD!q`2sBnX83D6Lob3b6f)nl{=*TXdGEI2>#c8_0Df#(`41X;lv)""")).decode()
prof=zlib.decompress(base64.b85decode(r"""c-n1MTW{hz5Ps)Zqz{ea#!wu3+c*wVU-tD#t3E~Eqg+cM7aBX1F3{h8W*ng9XeDs$@yvMUo6qA>ugd1tdKO8kRjz}(A8Z!#k<wkCYU|goY_yfqm?r$dN53qkW1TxF)MPiZ%EHkB^GKKLzH6+VzI~v~b@cTExt+mGU(dkosCIu=^XQc7F=M!QlFd+ZN2ee=jPQWGNuA+z9Ah&kWOvk018<(*Jh)CgX5?n(CS&HOLU?n=+{9;hZp;TaWwteLw#LDS8ULK!cuzlWwk~_T`EdUn4VtZvW->w`WaLRc+O%b6l})J~Ou1+~<F6D`UK+S~>AK`3UV?ZT%=i*y2oQ+g#Zrjr9FFo~!shJJXH<*w_WhbY^0?P+WDu5OKvxrh1*2HXsFcxEia2ER(tW>i5EIZHGn$aGCjOXRs4^*%|EW>{=A?Q6WS_0HYE|Fm&a<U1^MPDEUWS<0cub&X3Vi-Gv6F1&pU+1971$Cr0U9|g@>N=e6+IH_pEzCZUaXqOT^D}@;DpY?47qhuDDyOjuzp&v9FJH-E%=L7^i_4V8O9gtO+$JYT1i}0y91~+36{;fe~>%mm2u>xZKJgH(@tWQo6=`_b*f9fj=ZU)D>0>*-0P$fs5WT~s+V;hHcX`<(eg?dKj5L1V&%FVghnNfU_*vsX*05p04phs5@2t|O68q)fCDqa(LI*lim>v&G0v4k(0y#&+jcS>^E$~La1u)jV<Hh*ghM#24+4mqT*SM8co$Ho#kV@ug7G>4Xn6fa%Z*svJh@ft)Pw_e3mMf?94EF@18wBq+28^5SIBE4{VBmTE`fPHqO!v}09O$ZjH~1)y$%lV0x{zqsEtg$qR!|I(=o%vKF*fTcY!$zelHg80A+}&<>}%=pi>OgyT6xvSb$9(hEM0UXV&b&AfL2tWr2B<r#jEz8owAwFhb68^(JZ)06+owzX?&FdQ~li;a)A?_yJs*X0Qept06fGuHc`>4c&nEwhNHrq22bTL0;1Q3%rXqVfq^g-WO$+J8{t2_SJwzEF)l%ly*%>3^dDNA+WPq;D562)#Bd-j&pW3%??P6!39KvS@i-Y_80~Z|KFnLL*N~)_dUhE&r>yk20f7!qdwyPY^}St0B_2)J?IwvdxEK=nL7Hzc8(y?RFR`-b`oWZ9MeX&+o=ya=T+vz_6`tFC$*hTOo?^b^f|}6SM9sO-u}e>J?_&gFSLLS3V6|?D%T1wy?_gEI(Gpenp(Fj0qrC|1A=CVNFi`$k8z~EDCp*7k#F+m(xyOzMhWCaL2Nh_xzQ-wLEU-pZwT4JK}B4toF`o#ugvujpz`VT`wij7=@pJ>ieJ+2MZt5hur@e5n8)#|U6H{7=AE|nT7W%WtKp8Xf$C&`oU*T}XL<p`2Nw1kfHi<L1-2cO!EU^VvYVvErxAUf_zmoHqlgu>Lyn)oVL{Lo#4M1dFV+^QcS+!;FboEVs1=4wXnWh=Vu)iY`Os<bJ>`F6KE55oJX90IY<wmC>^z_O&NdA30@!Rm^%<dq9vxIL`Qf#}H(mosR0BLP05HVd)~^=`C=IW|f2V@d*Z""")).decode()
main=r'''
using K=bitset<13824>;
K masks[6],common[9];int cnt[9]={};int expandTo[4913][8];
void prepare(){
 for(auto&c:common)c.set();
 for(int i=0;i<13824;i++){int j=0;for(int w:{576,24,1}){int t=i/w%24;
 masks[j++][i]=(t%12)/4>0;masks[j++][i]=t%4>0;}}
 for(int i=0;i<4913;i++)for(int s=0;s<8;s++){
 int n=0,j=0;for(int w:{289,17,1}){auto x=state(i/w%17);
 int sign=x.c<2?x.c:(s>>j&1);n=n*24+12*sign+4*x.a+x.b;j++;}
 expandTo[i][s]=n;
 }}
K rights(const B&b){
 K c;for(int i=b._Find_first();i<4913;i=b._Find_next(i))for(int j:expandTo[i])c.set(j);
 int j=0;for(int w:{576,24,1})for(int d:{4,1}){
 for(int s=0;s<(d==4?2:3);s++)c|=(c&masks[j])>>(w*d);j++;}
 return c;
}
int main(){
 prepare();census(16);
 vector<G> gs;for(int i=0;i<2;i++){G g;cin>>g.n;for(int j=0;j<g.n;j++)cin>>g.a[j];gs.push_back(g);}
 for(int n=4;n<=16;n+=2)for(auto&g:cub[n])gs.push_back(g);
 // Accumulate unsymmetrised classes, then permute their intersections just once.
 for(auto&g:gs)for(int v=0;v<g.n;v++){
 Piece h(g,v);if(!h.connected())continue;
 int a=0;for(int j=0;j<3;j++)if(h.g.a[h.p[(j+1)%3]]>>h.p[(j+2)%3]&1)a|=1<<j;
 common[a]&=rights(h.profiles());cnt[a]++;
 }
 array<K,9> pooled;for(auto&b:pooled)b.set();int tot[9]={};int p[]={0,1,2};
 do{for(int a=0;a<8;a++)if(cnt[a]){
 int target=0;for(int j=0;j<3;j++)target|=((a>>p[j])&1)<<j;
 for(int i=0;i<13824;i++){int t[]={i/576,i/24%24,i%24};
 int q=576*t[p[0]]+24*t[p[1]]+t[p[2]];
 if(!common[a][i]){pooled[target].reset(q);pooled[8].reset(q);}}
 tot[target]+=cnt[a];tot[8]+=cnt[a];}
 }while(next_permutation(p,p+3));
 ofstream f("rules");for(int a=0;a<=8;a++)if(tot[a]){
 K b=pooled[a];int j=0;
 for(int w:{576,24,1})for(int d:{4,1})b&=~((pooled[a]&masks[j++])>>(w*d));
 cout<<"adjacency mask "<<a<<" layouts "<<tot[a]<<" shared contracts "<<pooled[a].count()<<" maximal "<<b.count()<<endl;
 f<<a;for(int i=b._Find_first();i<13824;i=b._Find_next(i))f<<" "<<i;f<<"\n";
 }
}
'''
with tempfile.TemporaryDirectory(dir=".") as d:
    p=Path(d)
    (p/"go.cpp").write_text(gen+prof+main)
    subprocess.run(["g++","-std=c++17","-O3","go.cpp","-o","go"],cwd=p,check=True)
    subprocess.run(["./go"],cwd=p,input="""14 28 76 515 1027 4129 2128 8226 3584 14336 1156 648 416 8464 4416
18 50 131077 74 16404 65545 8257 32804 26624 45056 99328 133632 132224 82176 416 4232 832 4624 3074
""",text=True,check=True,timeout=240)
    rules=(p/"rules").read_bytes()
    print("RULES",base64.b85encode(zlib.compress(rules,9)).decode(),flush=True)
rows={r[0]:r[1:] for l in rules.splitlines() if (r:=list(map(int,l.split())))}
P=nx.petersen_graph()
N=[sorted(P[i]) for i in range(10)]
# Port domain tuple = (permitted low sign, min C distance, min D distance).
# Sign 2 means no low colour occurs. In a bare piece a high colour is known.
def entry(x):
    return x//12,x//4%3,x%4
domains={a:[tuple(entry(i//w%24) for w in (576,24,1)) for i in ids]
         for a,ids in rows.items()}
domains[-1]=[((0,2,3),)*3,((1,2,3),)*3,((2,0,3),)*3,((2,2,0),)*3]

# Reified thresholds avoid pairwise cross-products of large local domains.
from pysat.formula import IDPool
from pysat.card import CardEnc
def solve(dom):
    ids=IDPool()
    f=[]
    for i in range(10):
        choices=[]
        for k,r in enumerate(domains[dom[i]]):
            q=ids.id(("q",i,k));choices.append(q)
            for j,(s,c,d) in enumerate(r):
                # "low sign may occur" indicators, and upper-bounded distance indicators
                for t in (0,1):
                    if s==t:f.append([-q,ids.id((i,j,0,t))])
                for a,y in [(1,c),(2,d)]:
                    for t in range(y,2+(a==2)):f.append([-q,ids.id((i,j,a,t))])
        f.append(choices)
    for i,j in P.edges:
        for t in (0,1):
            f.append([-ids.id((i,N[i].index(j),0,t)),-ids.id((j,N[j].index(i),0,t))])
    for u in P:
        def paths(path,L):
            v=path[-1]
            if len(path)>1 and u<v and L<=3:
                i=N[u].index(path[1]);j=N[v].index(path[-2])
                for a,r in [(1,2),(2,3)]:
                    for t in range(r-L+1):
                        f.append([-ids.id((u,i,a,t)),-ids.id((v,j,a,r-L-t))])
            if L>=3:return
            for w in N[v]:
                if w not in path:
                    inner=0
                    if len(path)>1 and dom[v]!=-1:
                        h=3-N[v].index(path[-2])-N[v].index(w)
                        inner=1 if dom[v]==8 or dom[v]>>h&1 else 2
                    paths(path+[w],L+1+inner)
        paths([u],0)
    with Solver(name="g4",bootstrap_with=f) as s:return s.solve()

# Only subset orbits are needed while all expanded vertices use the same domain.
aut=list(nx.algorithms.isomorphism.GraphMatcher(P,P).isomorphisms_iter())
for a in (8,0,7):
    seen=set()
    stats={}
    for k in range(1,11):
        ans=[]
        for S in itertools.combinations(range(10),k):
            if S in seen:continue
            seen.update(tuple(sorted(h[v] for v in S)) for h in aut)
            ans.append(solve([a if v in S else -1 for v in P]))
        stats[k]=(sum(ans),len(ans))
    print("shared domain",a,"certified subset orbits / total",stats,flush=True)
```
