```python
from pathlib import Path
from itertools import permutations, combinations
from functools import lru_cache
from collections import Counter
import zlib, base64, tempfile, subprocess, time
import networkx as nx
from pysat.solvers import Solver
from pysat.formula import IDPool

# Two arbitrary holes, independently bare/triangle templates everywhere else.
# Permit D at every port. For each exterior witness cover ALL compatible
# two-piece rectangles, not just the rectangle for the queried pair.
gen=zlib.decompress(base64.b85decode(r"""c-n<l+j65g5PkPokl7jv6|%>8oZU%;*vEW<=fy=*TofDQ2p1AF*u?Yg+buzGQcmrQ+`4tQ&N<y?@>e0VeUl3(Obe~PDV=A&Kifu=Mip}7$mB(+Ly`#xc38i-;*C_rMhaLdq;?LOw{lw2)j~J5be^8lrr7I3J{_t<Ry9(4En#PKbYFdPG}9-0O6j`EwDZtS9K0a;oF#Rg9K#h|%%h|`vx)PoDso47xZhG7kEBbK5;a7+;YZiK@sf2LN72y@2w`Zy@}LRBBiP5@ZXuZUlz;F9#~&|_KaR)oL|s+dBUvSt?w+gK+$|u>B9yG~eNsGo07$YfV#4`?^e-(~l2(u(F;PXPt2#U+MIFL*3>-y{P=nj6`!%~3ZCKmE+Ab{E&Srq&qi6@uuV;rwZJ*L4E4{9uyE9>ZN;RZ%9ytBU`=G0cAqTjYC9;y9Ny&L|H}t2I5ugP_GDf<zs`idL><i7Glf4qmZmk@359fY5IkQuZQ^@JY)2^qdzzFH`i>x$Z5CcTe2n1*4r0ZqOfoOZZ<eHVNba@F^(=}kbnI&rwQb}T05n!`)r{!Dl_C7@bT5=h}D9eH6e5Q(%@JN*P2I;{1ogBQJF#8tJpI~V%l9HY6r5m$B`ZcS96Q2e&6-x8FyAQ;mNe2HHlE_dJQQ*3R9pZg*;)QiIEHe}I6wXQ46QMpt*vu^X-O8z9;S&w?Fd3h*o2_>-sjc*PO!++9Cbd_S(Tt)W08=jxWvS3STc2X8gup`V)2W4egZmvjkWXsaFxt?+3)xG<9^P_v#I|hf@-3XV=z2q@DTyC@b4z04{_)aRZ|hFC1SMm<U6NyN<0^TR54wNlDFgBGjOCCzO!8SFO>f9&sn`_KBmT(`sD4Zl>H%VI)xM!11n>)QoQao%K6>Q!RfRBxN>==(`XxLy!epR0Px{(<h@7lR*TFwAJyd&v2AkLxQzRai5Ym(o(>IbvSI)Yn$N2tgy?5Q524@Q60>+>pzr(nI@k}-|;U#`c6aR?nHeoU$Rilg;_QeZmw(p{%JwS*xRMnh<SGu6LG`OQbZt3m(jxOha&(A%hw&yOH47u^ZB<gJ9G_tC5QH%UZ2_0I{BBvBbl!AH6q0xNp#@>UoK_NUh`#twiZIVm_U?j7;mR}cEC%Cnl*>1`*-lY_;Jf>%M79bf1mT=*0uVJKt$APJgkeL!deooNszXo#|-y;VyCKvU;0fa8XTPq5JQ91VY_z-t%9ZZ9meBfz2!yZjKcp~32^Jl=J7JZ*>X1NDP2t!s{T3e&W6~M*BA0s%Mdz<QX5kqGLH<}Mf(8PMAY5&`DC<m+x9TR#SCyxf(mY{|)x~45**67pFG#QN48p&w1)=2*^!{sL#GRzKig2LX6fs#vamt7qJ=X`0f!@F?xeNS6{`gew&;g9QDo^M<skS1}cQOnY`rVKTG(Uq^o>a3X8fK<$dg4W5*Jfpdp?_xHR-}V$8FGSEooO>BI5~SuG+P#qt9Oa{CE{HgfwOI07R)$=DTd>lH&xwnd8-~hJr0#AY4Hn@cHc`Y{vQfzRviqGCG6pXFgqD7<i|xR1>F;{;5_VHH{D<qxuS?G7BboBbw+WJM)lpdIh5wzxuq0n4czf@a^I&=1-QqKM^T7xxcz)**K00+6ezD!q`2sBnX83D6Lob3b6f)nl{=*TXdGEI2>#c8_0Df#(`41X;lv)""")).decode()
prof=zlib.decompress(base64.b85decode(r"""c-n1MTW{hz5Ps)Zqz{ea#!wu3+c*wVU-tD#t3E~Eqg+cM7aBX1F3{h8W*ng9XeDs$@yvMUo6qA>ugd1tdKO8kRjz}(A8Z!#k<wkCYU|goY_yfqm?r$dN53qkW1TxF)MPiZ%EHkB^GKKLzH6+VzI~v~b@cTExt+mGU(dkosCIu=^XQc7F=M!QlFd+ZN2ee=jPQWGNuA+z9Ah&kWOvk018<(*Jh)CgX5?n(CS&HOLU?n=+{9;hZp;TaWwteLw#LDS8ULK!cuzlWwk~_T`EdUn4VtZvW->w`WaLRc+O%b6l})J~Ou1+~<F6D`UK+S~>AK`3UV?ZT%=i*y2oQ+g#Zrjr9FFo~!shJJXH<*w_WhbY^0?P+WDu5OKvxrh1*2HXsFcxEia2ER(tW>i5EIZHGn$aGCjOXRs4^*%|EW>{=A?Q6WS_0HYE|Fm&a<U1^MPDEUWS<0cub&X3Vi-Gv6F1&pU+1971$Cr0U9|g@>N=e6+IH_pEzCZUaXqOT^D}@;DpY?47qhuDDyOjuzp&v9FJH-E%=L7^i_4V8O9gtO+$JYT1i}0y91~+36{;fe~>%mm2u>xZKJgH(@tWQo6=`_b*f9fj=ZU)D>0>*-0P$fs5WT~s+V;hHcX`<(eg?dKj5L1V&%FVghnNfU_*vsX*05p04phs5@2t|O68q)fCDqa(LI*lim>v&G0v4k(0y#&+jcS>^E$~La1u)jV<Hh*ghM#24+4mqT*SM8co$Ho#kV@ug7G>4Xn6fa%Z*svJh@ft)Pw_e3mMf?94EF@18wBq+28^5SIBE4{VBmTE`fPHqO!v}09O$ZjH~1)y$%lV0x{zqsEtg$qR!|I(=o%vKF*fTcY!$zelHg80A+}&<>}%=pi>OgyT6xvSb$9(hEM0UXV&b&AfL2tWr2B<r#jEz8owAwFhb68^(JZ)06+owzX?&FdQ~li;a)A?_yJs*X0Qept06fGuHc`>4c&nEwhNHrq22bTL0;1Q3%rXqVfq^g-WO$+J8{t2_SJwzEF)l%ly*%>3^dDNA+WPq;D562)#Bd-j&pW3%??P6!39KvS@i-Y_80~Z|KFnLL*N~)_dUhE&r>yk20f7!qdwyPY^}St0B_2)J?IwvdxEK=nL7Hzc8(y?RFR`-b`oWZ9MeX&+o=ya=T+vz_6`tFC$*hTOo?^b^f|}6SM9sO-u}e>J?_&gFSLLS3V6|?D%T1wy?_gEI(Gpenp(Fj0qrC|1A=CVNFi`$k8z~EDCp*7k#F+m(xyOzMhWCaL2Nh_xzQ-wLEU-pZwT4JK}B4toF`o#ugvujpz`VT`wij7=@pJ>ieJ+2MZt5hur@e5n8)#|U6H{7=AE|nT7W%WtKp8Xf$C&`oU*T}XL<p`2Nw1kfHi<L1-2cO!EU^VvYVvErxAUf_zmoHqlgu>Lyn)oVL{Lo#4M1dFV+^QcS+!;FboEVs1=4wXnWh=Vu)iY`Os<bJ>`F6KE55oJX90IY<wmC>^z_O&NdA30@!Rm^%<dq9vxIL`Qf#}H(mosR0BLP05HVd)~^=`C=IW|f2V@d*Z""")).decode()

main=r'''
namespace hole18 {
struct T{G g;int v;B sig;array<B,6> lang;};
vector<T> ts;B comp[4913],shortcut[8];int pm[6][4913],ord[6][3];
const int Q=48*48*48;using K=bitset<Q>;K masks[3][4];uint64_t hits[Q][39]{};int wt[3]={2304,48,1};
int code(int x,int y,int z){return 2304*x+48*y+z;}
int run(){
 init();int p[]={0,1,2},k=0;
 do{copy(p,p+3,ord[k]);for(int i=0;i<4913;i++){int t[]={i/289,i/17%17,i%17};
 pm[k][i]=idx(t[p[0]],t[p[1]],t[p[2]]);}k++;}while(next_permutation(p,p+3));
 for(int i=0;i<Q;i++)for(int j=0;j<3;j++){int t=i/wt[j]%48;
 masks[j][0][i]=t/4%3>0;masks[j][1][i]=t%4>0;masks[j][2][i]=!(t/12&1);masks[j][3][i]=!(t/12&2);}
 for(int i=0;i<4913;i++){
 S x[]={state(i/289),state(i/17%17),state(i%17)};
 for(int a=0;a<8;a++){bool ok=true;for(int j=0;j<3;j++)if((a>>j&1)&&!x[(j+1)%3].b&&!x[(j+2)%3].b)ok=false;
 if(ok)shortcut[a].set(i);}
 for(int j=0;j<4913;j++){bool ok=true;int l=0;
 for(int w:{289,17,1}){auto y=state(j/w%17),u=x[l++];if((u.c<2&&u.c==y.c)||u.a+y.a<2||u.b+y.b<3){ok=false;break;}}
 if(ok)comp[i].set(j);}}
 census(16);vector<G>gs;for(int n=4;n<=16;n+=2)for(auto&g:cub[n])gs.push_back(g);
 G a,b;a.n=14;a.a={28,76,515,1027,4129,2128,8226,3584,14336,1156,648,416,8464,4416};gs.push_back(a);
 b.n=18;b.a={50,131077,74,16404,65545,8257,32804,26624,45056,99328,133632,132224,82176,416,4232,832,4624,3074};gs.push_back(b);
 int total=0;for(auto&g:gs)for(int v=0;v<g.n;v++){
 Piece h(g,v);if(!h.connected())continue;total++;
 B s=h.profiles(),l;int a=0;for(int j=0;j<3;j++)if(h.g.a[h.p[(j+1)%3]]>>h.p[(j+2)%3]&1)a|=1<<j;
 for(int i=s._Find_first();i<4913;i=s._Find_next(i))l|=comp[i];l&=shortcut[a];
 bool done=false;for(auto&t:ts){for(auto&f:t.lang)if((f&~l).none()){done=true;break;}if(done)break;}if(done)continue;
 T t{g,v,s,{}};for(int i=l._Find_first();i<4913;i=l._Find_next(i))for(int j=0;j<6;j++)t.lang[j].set(pm[j][i]);
 ts.erase(remove_if(ts.begin(),ts.end(),[&](const T&u){for(auto&f:t.lang)if((f&~u.lang[0]).none())return true;return false;}),ts.end());
 ts.push_back(move(t));}
 assert(total==72924&&ts.size()==410);
 ofstream out("desc");
 for(int h=0;h<(int)ts.size();h++){
 auto&t=ts[h];B cl=closure(t.sig),mx=t.sig;K r;
 for(int i=cl._Find_first();i<4913;i=cl._Find_next(i))for(int j=0;j<3;j++)for(int z:nxt[j][i])if(z>=0)mx.reset(z);
 for(int i=mx._Find_first();i<4913;i=mx._Find_next(i)){
 int z[3],j=0;for(int w:{289,17,1}){auto x=state(i/w%17);z[j++]=12*(x.c<2?(1<<x.c):0)+4*x.a+x.b;}r.set(code(z[0],z[1],z[2]));}
 for(int j=0;j<3;j++){int w=wt[j];
 for(int i=0;i<2;i++)r|=(r&masks[j][0])>>(4*w);
 for(int i=0;i<3;i++)r|=(r&masks[j][1])>>w;
 r|=(r&masks[j][2])<<(12*w);r|=(r&masks[j][3])<<(24*w);}
 for(int q=r._Find_first();q<Q;q=r._Find_next(q)){
 int z[]={q/2304,q/48%48,q%48};for(int k=0;k<6;k++){auto&p=ord[k];int j=code(z[p[0]],z[p[1]],z[p[2]]),u=6*h+k;
 hits[j][u/64]|=1ull<<(u%64);}}
 for(int k=0;k<6;k++){out<<t.g.n<<" "<<t.v<<" "<<k;for(int j=0;j<t.g.n;j++)out<<" "<<t.g.a[j];
 for(int i=mx._Find_first();i<4913;i=mx._Find_next(i))out<<" "<<pm[k][i];out<<"\n";}
 }
 ofstream f("hits",ios::binary);f.write((char*)hits,sizeof(hits));return 0;
}}
int main(){return hole18::run();}
'''
start=time.monotonic()
with tempfile.TemporaryDirectory(dir=".") as d:
    p=Path(d);(p/"go.cpp").write_text(gen+prof+main)
    subprocess.run(["g++","-O3","-std=c++17","go.cpp","-o","go"],cwd=p,check=True)
    subprocess.run(["./go"],cwd=p,check=True,timeout=140)
    data=(p/"hits").read_bytes()
    desc=[list(map(int,l.split())) for l in (p/"desc").read_text().splitlines()]
n=len(desc);assert n==2460;full=(1<<n)-1
profs=[r[3+r[0]:] for r in desc]
@lru_cache(None)
def bits(t):
    q=2304*t[0]+48*t[1]+t[2]
    return int.from_bytes(data[q*312:(q+1)*312],"little")
def state(t):
    if t<12:return t//6,1+t%6//3,1+t%3
    return (2,0,t-11) if t<15 else (3,t-14,0)
def meet(t,m,c,d):return 12*((t//12)&m)+4*max(t//4%3,c)+max(t%4,d)
P=nx.petersen_graph();N=[sorted(P[i]) for i in P];R=(1,1,2,3)
aut=list(nx.algorithms.isomorphism.GraphMatcher(P,P).isomorphisms_iter())
def geometry(S,T):
    def end(x,y):return (x,N[x].index(y) if x in (*S,*T) else 0)
    g=nx.Graph()
    for x,y in P.edges:g.add_edge(end(x,y),end(y,x))
    ports=[(x,j) for x in S for j in range(3)]
    for x in T:g.add_edges_from(combinations([(x,j) for j in range(3)],2))
    outside=dict(nx.all_pairs_shortest_path_length(g,cutoff=3))
    links=[(i,j,d) for i in range(3) for j in range(3,6)
           if (d:=outside[ports[i]].get(ports[j],4))<=3]
    for x in S:g.add_edges_from(combinations([(x,j) for j in range(3)],2))
    return ports,sorted(set(g)-set(ports)),dict(nx.all_pairs_shortest_path_length(g)),links

def fullcheck(S,T,layout):
    per=list(permutations(range(3)));g=nx.Graph();ends={}
    for x in P:
        if x in S:
            r=desc[layout[S.index(x)]];nn,v,k=r[:3];adj=r[3:3+nn]
            ps=[j for j in range(nn) if adj[v]>>j&1]
            ends[x]=[(x,ps[j]) for j in per[k]]
            for j in range(nn):
                if j==v:continue
                g.add_node((x,j))
                g.add_edges_from(((x,i),(x,j)) for i in range(j) if i!=v and adj[j]>>i&1)
        elif x in T:
            ends[x]=[(x,j) for j in range(3)];g.add_edges_from(combinations(ends[x],2))
        else:g.add_node((x,0));ends[x]=[(x,0)]*3
    for x,y in P.edges:g.add_edge(ends[x][N[x].index(y)],ends[y][N[y].index(x)])
    g=nx.convert_node_labels_to_integers(g,ordering="sorted")
    assert nx.is_connected(g) and all(d==3 for _,d in g.degree())
    f=[]
    for i in g:
        a=[4*i+c+1 for c in range(4)];f.append(a);f.extend([-u,-v] for u,v in combinations(a,2))
    for i,ds in nx.all_pairs_shortest_path_length(g,cutoff=3):
        for j,d in ds.items():
            if j>i:f.extend([-4*i-c-1,-4*j-c-1] for c,r in enumerate(R) if d<=r)
    with Solver(name="m22",bootstrap_with=f) as s:ok=s.solve()
    print("full graph SAT",ok,"graph6",nx.to_graph6_bytes(g,header=False).strip(),flush=True)
    if not ok:
        print("candidate edges",sorted(g.edges()),flush=True)
        with Solver(name="g4",bootstrap_with=f) as s:assert not s.solve()
        raise SystemExit

def run(S,T):
    ports,V,ds,links=geometry(S,T)
    ids=IDPool();f=[]
    vx=[[ids.id(("x",i,c)) for c in range(4)] for i in range(len(V))]
    pt=[[ids.id(("t",i,t)) for t in range(17)] for i in range(6)]
    for i,x in enumerate(V):
        f.append(vx[i]);f.extend([-u,-v] for u,v in combinations(vx[i],2))
        for j,y in enumerate(V[:i]):
            f.extend([-vx[i][c],-vx[j][c]] for c,r in enumerate(R) if ds[x][y]<=r)
        for j,p in enumerate(ports):
            d=ds[p][x]
            for t in range(17):
                k,a,b=state(t);q=pt[j][t]
                if k<2 and d==1:f.append([-q,-vx[i][k]])
                if d+a<=2:f.append([-q,-vx[i][2]])
                if d+b<=3:f.append([-q,-vx[i][3]])
    for i,j,d in links:
        for t in range(17):
            s,a,b=state(t)
            for u in range(17):
                z,c,h=state(u)
                if (d==1 and s==z and s<2) or a+c+d<=2 or b+h+d<=3:f.append([-pt[i][t],-pt[j][u]])
    splits={d:[(m,c,h,(3^m if d==1 else 3),max(0,3-d)-c,4-d-h)
               for m in (range(4) if d==1 else (3,)) for c in range(max(0,3-d)+1)
               for h in range(5-d)] for d in (1,2,3)}
    with Solver(name="g4",bootstrap_with=f) as solver:
        added=set();gates={};groups={full:full};steps=0
        while groups:
            yy,xx=next(iter(groups.items()))
            layout=[(v&-v).bit_length()-1 for v in (xx,yy)]
            gates2=[]
            for j,h in enumerate(layout):
                if (j,h) not in gates:
                    gate=ids.id(("gate",j,h));gates[j,h]=gate;cl=[-gate]
                    for z in profs[h]:
                        q=ids.id(("prof",j,z));cl.append(q)
                        if (j,z) in added:continue
                        added.add((j,z))
                        for l,w in enumerate((289,17,1)):solver.add_clause([-q,pt[3*j+l][z//w%17]])
                    solver.add_clause(cl)
                gates2.append(gates[j,h])
            if not solver.solve(assumptions=gates2):
                print("conservative hole",S,T,layout,flush=True);fullcheck(S,T,layout);return False,steps
            pos=set(solver.get_model());col=[next(c for c in range(4) if vx[i][c] in pos) for i in range(len(V))]
            req=[]
            for p in ports:
                m,a,b=3,0,0
                for x,c in zip(V,col):
                    d=ds[p][x]
                    if c<2 and d==1:m&=~(1<<c)
                    if c==2:a=max(a,3-d)
                    if c==3:b=max(b,4-d)
                req.append(12*m+4*a+b)
            rects={tuple(req)}
            for i,j,d in links:
                new=set()
                for r in rects:
                    for m,c,h,o,e,f0 in splits[d]:
                        q=list(r);q[i]=meet(q[i],m,c,h);q[j]=meet(q[j],o,e,f0)
                        if bits(tuple(q[:3])) and bits(tuple(q[3:])):new.add(tuple(q))
                rects=new
            merged={}
            for r in rects:
                a=bits(r[:3]);b=bits(r[3:])
                if a and b:merged[a]=merged.get(a,0)|b
            assert any(a>>layout[0]&1 and b>>layout[1]&1 for a,b in merged.items())
            for a,b in merged.items():
                new={}
                for y,x in groups.items():
                    if not y&b or not x&a:new[y]=new.get(y,0)|x;continue
                    if x&~a:new[y]=new.get(y,0)|(x&~a)
                    if y&~b:new[y&~b]=new.get(y&~b,0)|(x&a)
                groups=new
            steps+=1
    return True,steps

print("preparation seconds",round(time.monotonic()-start,1),flush=True)
for S in [(0,1),(0,2)]:
    stab=[h for h in aut if {h[x] for x in S}==set(S)]
    out=sorted(set(P)-set(S));seen=set();hist=Counter();nw=0;mx=0
    for k in range(9):
        for T in combinations(out,k):
            if T in seen:continue
            orbit={tuple(sorted(h[x] for x in T)) for h in stab};seen.update(orbit)
            if time.monotonic()-start>273:
                print("time frontier",S,T,"certified masks",sum(hist.values()),"by count",sorted(hist.items()),flush=True);raise SystemExit
            ok,c=run(S,T);nw+=c;mx=max(mx,c)
            if ok:hist[k]+=len(orbit)
        print("holes",S,"triangles",k,"certified masks",hist[k],"cumulative exterior witnesses",nw,
              "max per orbit",mx,"seconds",round(time.monotonic()-start,1),flush=True)
    print("two-hole lifted total",S,sum(hist.values()),"of 256",flush=True)
```
