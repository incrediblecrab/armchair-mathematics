```python
from pathlib import Path
import tempfile, subprocess, zlib, base64, itertools
import networkx as nx
from pysat.solvers import Solver
from pysat.formula import IDPool

# Instead of requiring every target piece to have the SAME port profile,
# ask which prototype profiles can be replaced after seeing the exterior.
# Use physically realized prototypes, so replacements can be made one at a time.
gen = r'''
#include <bits/stdc++.h>
using namespace std;
using U=unsigned;
int lo(U a){return __builtin_ctz(a);}
int pc(U a){return __builtin_popcount(a);}
struct G{
 int n=0;array<U,20>a{};
 void e(int x,int y){assert(x!=y&&!(a[x]>>y&1));a[x]|=1u<<y;a[y]|=1u<<x;}
 void d(int x,int y){a[x]^=1u<<y;a[y]^=1u<<x;}
 int root()const{for(int j=0;j<n;j++)if(pc(a[j])==2)return j;abort();}
 vector<pair<int,int>> es()const{vector<pair<int,int>> z;for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(a[i]>>j&1)z.emplace_back(i,j);return z;}
};
string canon(const G&g,vector<U> c){
 for(;;){bool split=false;
 for(U s:c){vector<U>d;for(U t:c){if(!(t&(t-1))){d.push_back(t);continue;}
 U b[4]={};for(U k=t;k;k&=k-1)b[pc(g.a[lo(k)]&s)]|=k&-k;
 for(U x:b)if(x)d.push_back(x);}
 if(d.size()>c.size()){c.swap(d);split=true;break;}}
 if(!split)break;}
 int z=-1,best=99;for(int i=0;i<(int)c.size();i++)if(pc(c[i])>1&&pc(c[i])<best)z=i,best=pc(c[i]);
 if(z<0){string s;for(int i=0;i<g.n;i++){U r=0;for(int j=0;j<i;j++)if(g.a[lo(c[i])]&c[j])r|=1u<<j;s+=char(r);s+=char(r>>8);}return s;}
 U t=c[z],seen=0;string res;
 for(U k=t;k;k&=k-1){U b=k&-k;bool twin=false;for(U h=seen;h;h&=h-1)
 if(!((g.a[lo(b)]^g.a[lo(h)])&~(b|(h&-h)))){twin=true;break;}
 if(twin)continue;seen|=b;auto d=c;d[z]=b;d.insert(d.begin()+z+1,t^b);
 string s=canon(g,d);if(res.empty()||s<res)res=move(s);}return res;
}
vector<G> cub[17],pole[17];
void dia(G&g,int a){for(auto [x,y]:vector<pair<int,int>>{{0,1},{0,2},{1,2},{1,3},{2,3}})g.e(a+x,a+y);}
void census(){
 int expect[]={0,0,1,2,5,19,85,509,4060};
 for(int n=4;n<=16;n++){unordered_set<string> keys;
 auto put=[&](G g){U full=(1u<<n)-1;vector<U> c={full};if(n%2){U b=1u<<g.root();c={b,full^b};}
 if(keys.insert(canon(g,c)).second)(n%2?pole[n]:cub[n]).push_back(g);};
 if(n%2){
 if(n>11)continue;
 for(auto&h:cub[n-1])for(auto [x,y]:h.es()){G g=h;int r=g.n++;g.d(x,y);g.e(x,r);g.e(r,y);put(g);}
 for(auto g:pole[n-2]){int t=g.root(),a=g.n++,b=g.n++,x=lo(g.a[t]),y=lo(g.a[t]^(1u<<x));
 g.d(t,x);g.d(t,y);g.e(t,a);g.e(t,b);g.e(a,b);g.e(a,x);g.e(b,y);put(g);}
 for(auto g:pole[n-4]){int t=g.root(),a=g.n;g.n+=4;dia(g,a);g.e(t,a);put(g);}continue;}
 if(n==4){G g;g.n=4;for(int i=0;i<4;i++)for(int j=0;j<i;j++)g.e(i,j);put(g);}
 for(auto&h:cub[n-2]){auto es=h.es();for(int i=0;i<(int)es.size();i++)for(int j=0;j<i;j++){
 auto[a,b]=es[i];auto[c,d]=es[j];G g=h;int x=g.n++,y=g.n++;g.d(a,b);g.d(c,d);
 g.e(a,x);g.e(b,x);g.e(c,y);g.e(d,y);g.e(x,y);put(g);}}
 for(int k=5;k<=n/2;k+=2)for(auto&h:pole[k])for(auto&j:pole[n-k]){
 G g=h;g.n=n;for(auto [a,b]:j.es())g.e(k+a,k+b);g.e(h.root(),k+j.root());put(g);}
 if(n>=8&&n%4==0){G g;g.n=n;for(int i=0;i<n;i+=4){dia(g,i);g.e(i+3,(i+4)%n);}put(g);}
 if(n==14){G g;g.n=n;for(int i=2;i<n;i+=4){dia(g,i);g.e(0,i);g.e(1,i+3);}put(g);}
 assert(int(cub[n].size())==expect[n/2]);}}
'''
prof=zlib.decompress(base64.b85decode(r"""c-n1MTW{hz5Ps)Zqz{ea#!wu3+c*wVU-tD#t3E~Eqg+cM7aBX1F3{h8W*ng9XeDs$@yvMUo6qA>ugd1tdKO8kRjz}(A8Z!#k<wkCYU|goY_yfqm?r$dN53qkW1TxF)MPiZ%EHkB^GKKLzH6+VzI~v~b@cTExt+mGU(dkosCIu=^XQc7F=M!QlFd+ZN2ee=jPQWGNuA+z9Ah&kWOvk018<(*Jh)CgX5?n(CS&HOLU?n=+{9;hZp;TaWwteLw#LDS8ULK!cuzlWwk~_T`EdUn4VtZvW->w`WaLRc+O%b6l})J~Ou1+~<F6D`UK+S~>AK`3UV?ZT%=i*y2oQ+g#Zrjr9FFo~!shJJXH<*w_WhbY^0?P+WDu5OKvxrh1*2HXsFcxEia2ER(tW>i5EIZHGn$aGCjOXRs4^*%|EW>{=A?Q6WS_0HYE|Fm&a<U1^MPDEUWS<0cub&X3Vi-Gv6F1&pU+1971$Cr0U9|g@>N=e6+IH_pEzCZUaXqOT^D}@;DpY?47qhuDDyOjuzp&v9FJH-E%=L7^i_4V8O9gtO+$JYT1i}0y91~+36{;fe~>%mm2u>xZKJgH(@tWQo6=`_b*f9fj=ZU)D>0>*-0P$fs5WT~s+V;hHcX`<(eg?dKj5L1V&%FVghnNfU_*vsX*05p04phs5@2t|O68q)fCDqa(LI*lim>v&G0v4k(0y#&+jcS>^E$~La1u)jV<Hh*ghM#24+4mqT*SM8co$Ho#kV@ug7G>4Xn6fa%Z*svJh@ft)Pw_e3mMf?94EF@18wBq+28^5SIBE4{VBmTE`fPHqO!v}09O$ZjH~1)y$%lV0x{zqsEtg$qR!|I(=o%vKF*fTcY!$zelHg80A+}&<>}%=pi>OgyT6xvSb$9(hEM0UXV&b&AfL2tWr2B<r#jEz8owAwFhb68^(JZ)06+owzX?&FdQ~li;a)A?_yJs*X0Qept06fGuHc`>4c&nEwhNHrq22bTL0;1Q3%rXqVfq^g-WO$+J8{t2_SJwzEF)l%ly*%>3^dDNA+WPq;D562)#Bd-j&pW3%??P6!39KvS@i-Y_80~Z|KFnLL*N~)_dUhE&r>yk20f7!qdwyPY^}St0B_2)J?IwvdxEK=nL7Hzc8(y?RFR`-b`oWZ9MeX&+o=ya=T+vz_6`tFC$*hTOo?^b^f|}6SM9sO-u}e>J?_&gFSLLS3V6|?D%T1wy?_gEI(Gpenp(Fj0qrC|1A=CVNFi`$k8z~EDCp*7k#F+m(xyOzMhWCaL2Nh_xzQ-wLEU-pZwT4JK}B4toF`o#ugvujpz`VT`wij7=@pJ>ieJ+2MZt5hur@e5n8)#|U6H{7=AE|nT7W%WtKp8Xf$C&`oU*T}XL<p`2Nw1kfHi<L1-2cO!EU^VvYVvErxAUf_zmoHqlgu>Lyn)oVL{Lo#4M1dFV+^QcS+!;FboEVs1=4wXnWh=Vu)iY`Os<bJ>`F6KE55oJX90IY<wmC>^z_O&NdA30@!Rm^%<dq9vxIL`Qf#}H(mosR0BLP05HVd)~^=`C=IW|f2V@d*Z""")).decode()
main=r'''
B comp[4913],shortcut[9],real[9],caps[30];int mult[30],pm[6][4913],am[6][8];
B lang(const B&s,int a){B b;for(int j=s._Find_first();j<4913;j=s._Find_next(j))b|=comp[j];return b&shortcut[a];}
void add(int g,const B&b){if(!mult[g])caps[g].set();caps[g]&=b;mult[g]++;}
int main(){
 init();int p[]={0,1,2},k=0;
 do{for(int a=0;a<8;a++)for(int j=0;j<3;j++)am[k][a]|=((a>>p[j])&1)<<j;
 for(int i=0;i<4913;i++){int t[]={i/289,i/17%17,i%17};pm[k][i]=idx(t[p[0]],t[p[1]],t[p[2]]);}k++;}
 while(next_permutation(p,p+3));
 for(int i=0;i<4913;i++){
 S x[]={state(i/289),state(i/17%17),state(i%17)};
 for(int a=0;a<=8;a++){bool ok=true;for(int j=0;j<3;j++){auto u=x[(j+1)%3],v=x[(j+2)%3];
 if(a==8){if(u.a+v.a<1||u.b+v.b<2)ok=false;}else if((a>>j&1)&&u.b+v.b==0)ok=false;}
 if(ok)shortcut[a].set(i);}
 for(int j=0;j<4913;j++){
 bool ok=true;int l=0;for(int w:{289,17,1}){auto y=state(j/w%17),u=x[l++];
 if((u.c<2&&u.c==y.c)||u.a+y.a<2||u.b+y.b<3){ok=false;break;}}
 if(ok)comp[i].set(j);}}
 for(int c=0;c<4;c++){int t=enc(c,c==2?0:2,c==3?0:3);real[8].set(idx(t,t,t));}
 census();vector<G>gs;for(int n=4;n<=16;n+=2)for(auto&g:cub[n])gs.push_back(g);
 for(int j=0;j<2;j++){G g;cin>>g.n;for(int i=0;i<g.n;i++)cin>>g.a[i];gs.push_back(g);}
 B tri=lang(Piece(gs[0],0).profiles(),7),bare=lang(real[8],8);
 for(auto&g:gs)for(int v=0;v<g.n;v++){
 Piece h(g,v);if(!h.connected())continue;
 int a=0;for(int j=0;j<3;j++)if(h.g.a[h.p[(j+1)%3]]>>h.p[(j+2)%3]&1)a|=1<<j;
 B s=h.profiles();real[a]|=s;B b=lang(s,a);
 add(0,b);add(1+pc(a),b);int role=(tri&~b).none()+2*(bare&~b).none();
 add(5+role,b);add(9+pc(a)*4+role,b);
 }
 B tmp[8];for(int a=0;a<8;a++)for(int j=0;j<6;j++)for(int i=real[a]._Find_first();i<4913;i=real[a]._Find_next(i))tmp[am[j][a]].set(pm[j][i]);
 for(int a=0;a<8;a++)real[a]=tmp[a];
 ofstream f("safe");
 for(int g=0;g<30;g++)if(mult[g]){
 B b=caps[g];for(int i=0;i<4913;i++)for(int j=0;j<6;j++)if(!caps[g][pm[j][i]]){b.reset(i);break;}
 int total=0;B safe[9],cl[9];for(int a=0;a<9;a++){
 for(int i=real[a]._Find_first();i<4913;i=real[a]._Find_next(i))
 if((comp[i]&shortcut[a]&~b).none())safe[a].set(i);
 cl[a]=closure(safe[a]);}
 f<<g;for(int a=0;a<9;a++){
 B mx=safe[a];for(int i=cl[a]._Find_first();i<4913;i=cl[a]._Find_next(i))
 for(int h=0;h<3;h++)for(int j:nxt[h][i])if(j>=0)mx.reset(j);
 for(int h=0;h<8;h++)if(h!=a&&(a==8||!(h&~a)))mx&=~cl[h];
 for(int i=mx._Find_first();i<4913;i=mx._Find_next(i)){f<<" "<<a*4913+i;total++;}
 }
 f<<"\n";cout<<"pool "<<g<<" ordered "<<6*mult[g]<<" shared exterior contexts "<<b.count()<<" maximal safe prototype states "<<total<<endl;
 }
}
'''
with tempfile.TemporaryDirectory(dir=".") as d:
    p=Path(d);(p/"go.cpp").write_text(gen+prof+main)
    subprocess.run(["g++","-std=c++17","-O3","go.cpp","-o","go"],cwd=p,check=True)
    subprocess.run(["./go"],cwd=p,input="""14 28 76 515 1027 4129 2128 8226 3584 14336 1156 648 416 8464 4416
18 50 131077 74 16404 65545 8257 32804 26624 45056 99328 133632 132224 82176 416 4232 832 4624 3074
""",text=True,check=True,timeout=240)
    fs=(p/"safe").read_bytes()
rows={r[0]:r[1:] for l in fs.splitlines() if (r:=list(map(int,l.split())))}
P=nx.petersen_graph()
N=[sorted(P[i]) for i in P]
def state(t):
    if t<12:return t//6,1+t%6//3,1+t%3
    if t<15:return 2,0,t-11
    return 3,t-14,0
bare=[(8,((c,0 if c==2 else 2,0 if c==3 else 3),)*3) for c in range(4)]
dom={k:[(a,tuple(state(i//w%17) for w in (289,17,1))) for v in vs for a,i in [divmod(v,4913)]] for k,vs in rows.items()}
dom[-1]=bare
def solve(tags):
    ids=IDPool();f=[]
    for i,tag in enumerate(tags):
        choices=[]
        for k,(a,r) in enumerate(dom[tag]):
            q=ids.id(("q",i,k));choices.append(q)
            for j,(s,c,d) in enumerate(r):
                if s<2:f.append([-q,ids.id((i,j,0,s))])
                for h,y in ((1,c),(2,d)):
                    for t in range(y,h+1):f.append([-q,ids.id((i,j,h,t))])
                if a==8:f.append([-q,ids.id(("zero",i,j))])
                if a==8 or a>>j&1:f.append([-q,ids.id(("one",i,j))])
        f.append(choices)
    for i,j in P.edges:
        for t in (0,1):f.append([-ids.id((i,N[i].index(j),0,t)),-ids.id((j,N[j].index(i),0,t))])
    for u in P:
        def paths(path):
            v=path[-1];joins=len(path)-1
            if joins and u<v:
                left=N[u].index(path[1]);right=N[v].index(path[-2])
                mid=[(y,3-N[y].index(x)-N[y].index(z)) for x,y,z in zip(path,path[1:],path[2:])]
                for inner in itertools.product((0,1),repeat=len(mid)):
                    ell=joins+sum(inner)
                    if ell>3:continue
                    guard=[-ids.id(("one" if a else "zero",i,j)) for (i,j),a in zip(mid,inner)]
                    for h,r in ((1,2),(2,3)):
                        for t in range(r-ell+1):
                            f.append(guard+[-ids.id((u,left,h,t)),-ids.id((v,right,h,r-ell-t))])
            if joins<3:
                for w in N[v]:
                    if w not in path:paths(path+[w])
        paths([u])
    with Solver(name="g4",bootstrap_with=f) as s:return s.solve()
auto=list(nx.algorithms.isomorphism.GraphMatcher(P,P).isomorphisms_iter())
seen=set();orbits=[]
for k in range(1,11):
    for S in itertools.combinations(range(10),k):
        if S in seen:continue
        seen.update(tuple(sorted(h[v] for v in S)) for h in auto)
        orbits.append(S)
for tag in range(9):
    if tag not in dom:continue
    fail=[S for S in orbits if not solve([tag if v in S else -1 for v in P])]
    print("prototype pool",tag,"certified subset orbits",len(orbits)-len(fail),"/",len(orbits),
          "failed by size",[sum(len(S)==k for S in fail) for k in range(1,11)],flush=True)
blob=base64.b85encode(zlib.compress(fs,9)).decode()
print("safe prototype file packed length",len(blob))
if len(blob)<12000:print("SAFE",blob)
else:
    small=b"\n".join(l for l in fs.splitlines() if int(l.split()[0])<=8)
    print("SAFE0_8",base64.b85encode(zlib.compress(small,9)).decode())
```
