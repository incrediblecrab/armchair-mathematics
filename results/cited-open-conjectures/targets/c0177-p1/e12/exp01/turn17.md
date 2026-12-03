```python
from pathlib import Path
from itertools import combinations, permutations
from collections import Counter
import base64, zlib, struct, tempfile, subprocess
import networkx as nx
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc

# Leave one expanded site until last. Its three neighbours constitute the
# exterior boundary. A single exterior colouring might admit EVERY deletion,
# even though no single interior colouring profile works for every deletion.
gen=zlib.decompress(base64.b85decode(r"""c-n<l+j65g5PkPokl7jv6|%>8oZU%;*vEW<=fy=*TofDQ2p1AF*u?Yg+buzGQcmrQ+`4tQ&N<y?@>e0VeUl3(Obe~PDV=A&Kifu=Mip}7$mB(+Ly`#xc38i-;*C_rMhaLdq;?LOw{lw2)j~J5be^8lrr7I3J{_t<Ry9(4En#PKbYFdPG}9-0O6j`EwDZtS9K0a;oF#Rg9K#h|%%h|`vx)PoDso47xZhG7kEBbK5;a7+;YZiK@sf2LN72y@2w`Zy@}LRBBiP5@ZXuZUlz;F9#~&|_KaR)oL|s+dBUvSt?w+gK+$|u>B9yG~eNsGo07$YfV#4`?^e-(~l2(u(F;PXPt2#U+MIFL*3>-y{P=nj6`!%~3ZCKmE+Ab{E&Srq&qi6@uuV;rwZJ*L4E4{9uyE9>ZN;RZ%9ytBU`=G0cAqTjYC9;y9Ny&L|H}t2I5ugP_GDf<zs`idL><i7Glf4qmZmk@359fY5IkQuZQ^@JY)2^qdzzFH`i>x$Z5CcTe2n1*4r0ZqOfoOZZ<eHVNba@F^(=}kbnI&rwQb}T05n!`)r{!Dl_C7@bT5=h}D9eH6e5Q(%@JN*P2I;{1ogBQJF#8tJpI~V%l9HY6r5m$B`ZcS96Q2e&6-x8FyAQ;mNe2HHlE_dJQQ*3R9pZg*;)QiIEHe}I6wXQ46QMpt*vu^X-O8z9;S&w?Fd3h*o2_>-sjc*PO!++9Cbd_S(Tt)W08=jxWvS3STc2X8gup`V)2W4egZmvjkWXsaFxt?+3)xG<9^P_v#I|hf@-3XV=z2q@DTyC@b4z04{_)aRZ|hFC1SMm<U6NyN<0^TR54wNlDFgBGjOCCzO!8SFO>f9&sn`_KBmT(`sD4Zl>H%VI)xM!11n>)QoQao%K6>Q!RfRBxN>==(`XxLy!epR0Px{(<h@7lR*TFwAJyd&v2AkLxQzRai5Ym(o(>IbvSI)Yn$N2tgy?5Q524@Q60>+>pzr(nI@k}-|;U#`c6aR?nHeoU$Rilg;_QeZmw(p{%JwS*xRMnh<SGu6LG`OQbZt3m(jxOha&(A%hw&yOH47u^ZB<gJ9G_tC5QH%UZ2_0I{BBvBbl!AH6q0xNp#@>UoK_NUh`#twiZIVm_U?j7;mR}cEC%Cnl*>1`*-lY_;Jf>%M79bf1mT=*0uVJKt$APJgkeL!deooNszXo#|-y;VyCKvU;0fa8XTPq5JQ91VY_z-t%9ZZ9meBfz2!yZjKcp~32^Jl=J7JZ*>X1NDP2t!s{T3e&W6~M*BA0s%Mdz<QX5kqGLH<}Mf(8PMAY5&`DC<m+x9TR#SCyxf(mY{|)x~45**67pFG#QN48p&w1)=2*^!{sL#GRzKig2LX6fs#vamt7qJ=X`0f!@F?xeNS6{`gew&;g9QDo^M<skS1}cQOnY`rVKTG(Uq^o>a3X8fK<$dg4W5*Jfpdp?_xHR-}V$8FGSEooO>BI5~SuG+P#qt9Oa{CE{HgfwOI07R)$=DTd>lH&xwnd8-~hJr0#AY4Hn@cHc`Y{vQfzRviqGCG6pXFgqD7<i|xR1>F;{;5_VHH{D<qxuS?G7BboBbw+WJM)lpdIh5wzxuq0n4czf@a^I&=1-QqKM^T7xxcz)**K00+6ezD!q`2sBnX83D6Lob3b6f)nl{=*TXdGEI2>#c8_0Df#(`41X;lv)""")).decode()
prof=zlib.decompress(base64.b85decode(r"""c-n1MTW{hz5Ps)Zqz{ea#!wu3+c*wVU-tD#t3E~Eqg+cM7aBX1F3{h8W*ng9XeDs$@yvMUo6qA>ugd1tdKO8kRjz}(A8Z!#k<wkCYU|goY_yfqm?r$dN53qkW1TxF)MPiZ%EHkB^GKKLzH6+VzI~v~b@cTExt+mGU(dkosCIu=^XQc7F=M!QlFd+ZN2ee=jPQWGNuA+z9Ah&kWOvk018<(*Jh)CgX5?n(CS&HOLU?n=+{9;hZp;TaWwteLw#LDS8ULK!cuzlWwk~_T`EdUn4VtZvW->w`WaLRc+O%b6l})J~Ou1+~<F6D`UK+S~>AK`3UV?ZT%=i*y2oQ+g#Zrjr9FFo~!shJJXH<*w_WhbY^0?P+WDu5OKvxrh1*2HXsFcxEia2ER(tW>i5EIZHGn$aGCjOXRs4^*%|EW>{=A?Q6WS_0HYE|Fm&a<U1^MPDEUWS<0cub&X3Vi-Gv6F1&pU+1971$Cr0U9|g@>N=e6+IH_pEzCZUaXqOT^D}@;DpY?47qhuDDyOjuzp&v9FJH-E%=L7^i_4V8O9gtO+$JYT1i}0y91~+36{;fe~>%mm2u>xZKJgH(@tWQo6=`_b*f9fj=ZU)D>0>*-0P$fs5WT~s+V;hHcX`<(eg?dKj5L1V&%FVghnNfU_*vsX*05p04phs5@2t|O68q)fCDqa(LI*lim>v&G0v4k(0y#&+jcS>^E$~La1u)jV<Hh*ghM#24+4mqT*SM8co$Ho#kV@ug7G>4Xn6fa%Z*svJh@ft)Pw_e3mMf?94EF@18wBq+28^5SIBE4{VBmTE`fPHqO!v}09O$ZjH~1)y$%lV0x{zqsEtg$qR!|I(=o%vKF*fTcY!$zelHg80A+}&<>}%=pi>OgyT6xvSb$9(hEM0UXV&b&AfL2tWr2B<r#jEz8owAwFhb68^(JZ)06+owzX?&FdQ~li;a)A?_yJs*X0Qept06fGuHc`>4c&nEwhNHrq22bTL0;1Q3%rXqVfq^g-WO$+J8{t2_SJwzEF)l%ly*%>3^dDNA+WPq;D562)#Bd-j&pW3%??P6!39KvS@i-Y_80~Z|KFnLL*N~)_dUhE&r>yk20f7!qdwyPY^}St0B_2)J?IwvdxEK=nL7Hzc8(y?RFR`-b`oWZ9MeX&+o=ya=T+vz_6`tFC$*hTOo?^b^f|}6SM9sO-u}e>J?_&gFSLLS3V6|?D%T1wy?_gEI(Gpenp(Fj0qrC|1A=CVNFi`$k8z~EDCp*7k#F+m(xyOzMhWCaL2Nh_xzQ-wLEU-pZwT4JK}B4toF`o#ugvujpz`VT`wij7=@pJ>ieJ+2MZt5hur@e5n8)#|U6H{7=AE|nT7W%WtKp8Xf$C&`oU*T}XL<p`2Nw1kfHi<L1-2cO!EU^VvYVvErxAUf_zmoHqlgu>Lyn)oVL{Lo#4M1dFV+^QcS+!;FboEVs1=4wXnWh=Vu)iY`Os<bJ>`F6KE55oJX90IY<wmC>^z_O&NdA30@!Rm^%<dq9vxIL`Qf#}H(mosR0BLP05HVd)~^=`C=IW|f2V@d*Z""")).decode()
main=r'''
namespace last17 {
B compat[4913],shortcut[8],common[8];int countByMask[8]{},pmap[6][4913];
int run(){
 int p[]={0,1,2},k=0;do{for(int i=0;i<4913;i++){
 int t[]={i/289,i/17%17,i%17};pmap[k][i]=idx(t[p[0]],t[p[1]],t[p[2]]);}k++;}while(next_permutation(p,p+3));
 for(int i=0;i<4913;i++){S x[]={state(i/289),state(i/17%17),state(i%17)};
 for(int a=0;a<8;a++){bool ok=true;for(int j=0;j<3;j++)if((a>>j&1)&&!x[(j+1)%3].b&&!x[(j+2)%3].b)ok=false;
 if(ok)shortcut[a].set(i);}
 for(int j=0;j<4913;j++){bool ok=true;int l=0;
 for(int w:{289,17,1}){auto y=state(j/w%17),u=x[l++];if((u.c<2&&u.c==y.c)||u.a+y.a<2||u.b+y.b<3){ok=false;break;}}
 if(ok)compat[i].set(j);}}
 census(16);vector<G>gs;for(int n=4;n<=16;n+=2)for(auto&g:cub[n])gs.push_back(g);
 G a,b;a.n=14;a.a={28,76,515,1027,4129,2128,8226,3584,14336,1156,648,416,8464,4416};gs.push_back(a);
 b.n=18;b.a={50,131077,74,16404,65545,8257,32804,26624,45056,99328,133632,132224,82176,416,4232,832,4624,3074};gs.push_back(b);
 vector<B> mins;
 for(auto&c:common)c.set();
 for(auto&g:gs)for(int v=0;v<g.n;v++){
 Piece h(g,v);if(!h.connected())continue;
 int a=0;for(int j=0;j<3;j++)if(h.g.a[h.p[(j+1)%3]]>>h.p[(j+2)%3]&1)a|=1<<j;
 B s=h.profiles(),l;for(int i=s._Find_first();i<4913;i=s._Find_next(i))l|=compat[i];l&=shortcut[a];
 common[a]&=l;countByMask[a]++;
 bool redundant=false;for(auto&r:mins)if((r&~l).none()){redundant=true;break;}
 if(redundant)continue;
 for(auto&pm:pmap){B q;for(int j=l._Find_first();j<4913;j=l._Find_next(j))q.set(pm[j]);
 bool rd=false;for(auto&r:mins)if((r&~q).none()){rd=true;break;}if(rd)continue;
 mins.erase(remove_if(mins.begin(),mins.end(),[&](const B&u){return(q&~u).none();}),mins.end());mins.push_back(q);}
 }
 assert(accumulate(countByMask,countByMask+8,0)==72924);
 B all;all.set();for(auto&b:common)all&=b;
 B sym=all;for(int i=0;i<4913;i++)for(auto&pm:pmap)if(!all[pm[i]])sym.reset(i);
 assert(sym.count()==158);
 ofstream f("langs",ios::binary);
 auto write=[&](const B&x){for(int j=0;j<4913;j+=8){unsigned char b=0;
 for(int z=0;z<8&&j+z<4913;z++)if(x[j+z])b|=1<<z;f.put(b);}};
 write(sym);for(auto&b:mins)write(b);
 cout<<"ordered minimal exterior languages "<<mins.size()<<" common contexts "<<sym.count()<<endl;return 0;
}}
int main(){return last17::run();}
'''
P=nx.petersen_graph()
N=[sorted(P[i]) for i in P]
R=(1,1,2,3)
autos=list(nx.algorithms.isomorphism.GraphMatcher(P,P).isomorphisms_iter())
def make(S,omitted=None):
    G=nx.Graph()
    def end(x,y):return (x,N[x].index(y) if x in S else 0)
    for x in P:
        if x==omitted:continue
        if x in S:G.add_edges_from(combinations([(x,j) for j in range(3)],2))
        else:G.add_node((x,0))
    for x,y in P.edges:
        if omitted not in (x,y):G.add_edge(end(x,y),end(y,x))
    return G,[] if omitted is None else [end(y,omitted) for y in N[omitted]]
def packing_cnf(g):
    pool=IDPool()
    lit=lambda v,c:pool.id((v,c))
    f=[]
    for x in g:
        a=[lit(x,c) for c in range(4)]
        f.append(a);f.extend([-u,-v] for u,v in combinations(a,2))
    ds=dict(nx.all_pairs_shortest_path_length(g))
    for x in g:
        for y in g:
            if x<y:f.extend([-lit(x,c),-lit(y,c)] for c,r in enumerate(R) if ds[x][y]<=r)
    return pool,lit,f,ds
def st(t):
    if t<12:return t//6,1+t%6//3,1+t%3
    return (2,0,t-11) if t<15 else (3,t-14,0)
def enc(k,c,d):
    return 6*k+3*(c-1)+d-1 if k<2 else 11+d if k==2 else 14+c
def ones(b):
    while b:
        m=b&-b;yield m.bit_length()-1;b^=m

# The exterior need only realize at least the advertised clearances, with
# exactly the advertised port colours. Each language is upward closed.
def context_solver(g,ports):
    pool,lit,f,ds=packing_cnf(g)
    for j,p in enumerate(ports):
        for t in range(17):
            q=pool.id(("s",j,t));k,a,b=st(t)
            f.append([-q,lit(p,k)])
            for x in g:
                if ds[p][x]<a:f.append([-q,-lit(x,2)])
                if ds[p][x]<b:f.append([-q,-lit(x,3)])
    s=Solver(name="g4",bootstrap_with=f)
    inserted=set()
    def select(mask):
        gate=pool.id(("gate",len(inserted),s.nof_clauses(),s.nof_vars()))
        clause=[-gate]
        for z in ones(mask):
            q=pool.id(("z",z));clause.append(q)
            if z not in inserted:
                inserted.add(z)
                for j,w in enumerate((289,17,1)):s.add_clause([-q,pool.id(("s",j,z//w%17))])
        s.add_clause(clause)
        if not s.solve(assumptions=[gate]):return None
        pos=set(s.get_model())
        col={x:next(c for c in range(4) if lit(x,c) in pos) for x in g}
        assert all(col[x]!=col[y] or ds[x][y]>R[col[x]] for x,y in combinations(g,2))
        sig=[]
        for p in ports:
            a=min([2]+[ds[p][x] for x in g if col[x]==2])
            b=min([3]+[ds[p][x] for x in g if col[x]==3])
            sig.append(enc(col[p],a,b))
        z=289*sig[0]+17*sig[1]+sig[2]
        assert mask>>z&1
        return z
    return s,select

with tempfile.TemporaryDirectory(dir=".") as d:
    p=Path(d);(p/"go.cpp").write_text(gen+prof+main)
    subprocess.run(["g++","-O3","-std=c++17","go.cpp","-o","go"],cwd=p,check=True)
    subprocess.run(["./go"],cwd=p,check=True,timeout=185)
    data=(p/"langs").read_bytes()
w=(4913+7)//8
assert len(data)%w==0
common,*mins=[int.from_bytes(data[i:i+w],"little") for i in range(0,len(data),w)]
print("COMMON",base64.b85encode(zlib.compress(common.to_bytes(w,"little"),9)).decode(),flush=True)
stab=[h for h in autos if h[0]==0]
seen=set();hist=Counter();fail=[]
for k in range(10):
    for S in combinations(range(1,10),k):
        if S in seen:continue
        orb={tuple(sorted(h[x] for x in S)) for h in stab};seen.update(orb)
        G,ports=make(S,0)
        s,select=context_solver(G,ports)
        with s:
            if select(common) is not None:
                hist[k,1]+=len(orb);continue
            rem=mins[:];used=0
            while rem:
                z=select(min(rem,key=int.bit_count))
                if z is None:break
                rem=[m for m in rem if not (m>>z&1)];used+=1
            if rem:fail.append((S,len(rem)));hist[k,0]+=len(orb)
            else:hist[k,max(2,used)]+=len(orb)
print("one arbitrary hole, other nine bare or triangles: (triangle count, exterior witness count) -> labelled masks",
      sorted(hist.items()),"failures",fail,flush=True)
if not fail:
    print("covered with a fixed hole and templates",437544*512,
          "fixed hole and nine independent bare/triangle-simulatable pieces or bare",437544*(1+173196+32784+154080)**9,flush=True)

# For the triangle-only controls, determine whether the restricted failures
# reflect truly forced D on an expanded piece, and the exact first onset.
seen=set();hist=Counter();examples={}
for k in range(11):
    for S in combinations(range(10),k):
        if S in seen:continue
        orb={tuple(sorted(h[x] for x in S)) for h in autos};seen.update(orb)
        G,_=make(S);pool,lit,f,ds=packing_cnf(G)
        ps=[lit(x,3) for x in G if x[0] in S]
        optimum=None
        for b in range(len(ps)+1):
            bound=CardEnc.atmost(ps,bound=b,vpool=pool).clauses if ps else []
            with Solver(name="m22",bootstrap_with=f+bound) as s:
                if not s.solve():continue
                m=set(s.get_model());col={x:next(c for c in range(4) if lit(x,c) in m) for x in G}
                assert sum(col[x]==3 for x in G if x[0] in S)==b
                assert all(col[x]!=col[y] or ds[x][y]>R[col[x]] for x,y in combinations(G,2))
                optimum=b;break
        assert (optimum is None)==(not S)
        hist[k,optimum]+=len(orb)
        if optimum and optimum not in examples:
            examples[optimum]=(S,"".join("ABCD"[col[x]] for x in sorted(G)))
print("triangle-only (expanded sites, minimum D on expanded vertices) -> labelled masks",
      sorted(hist.items(),key=lambda z:z[0][0]),"first witnesses in lexicographic vertex/port order",examples,flush=True)
```
