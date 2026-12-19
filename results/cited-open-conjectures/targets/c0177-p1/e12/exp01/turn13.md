```python
from pathlib import Path
from itertools import permutations, combinations, product
from collections import Counter
import struct, zlib, base64, tempfile, subprocess
import networkx as nx
from pysat.solvers import Solver
from pysat.formula import IDPool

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
 if(n%2){if(n>11)continue;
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
B comp[4913],shortcut[9],observed[9],caps[30];int mult[30],pm[6][4913],am[6][8];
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
 for(int c=0;c<4;c++){int t=enc(c,c==2?0:2,c==3?0:3);observed[8].set(idx(t,t,t));}
 census();vector<G>gs;for(int n=4;n<=16;n+=2)for(auto&g:cub[n])gs.push_back(g);
 for(int j=0;j<2;j++){G g;cin>>g.n;for(int i=0;i<g.n;i++)cin>>g.a[i];gs.push_back(g);}
 B tri=lang(Piece(gs[0],0).profiles(),7),bare=lang(observed[8],8);
 for(auto&g:gs)for(int v=0;v<g.n;v++){
 Piece h(g,v);if(!h.connected())continue;
 int a=0;for(int j=0;j<3;j++)if(h.g.a[h.p[(j+1)%3]]>>h.p[(j+2)%3]&1)a|=1<<j;
 B s=h.profiles();observed[a]|=s;B b=lang(s,a);
 add(0,b);add(1+pc(a),b);int role=int((tri&~b).none())+2*int((bare&~b).none());
 add(5+role,b);add(9+pc(a)*4+role,b);
 }
 assert(mult[0]==72924);
 B tmp[8];for(int a=0;a<8;a++)for(int j=0;j<6;j++)for(int i=observed[a]._Find_first();i<4913;i=observed[a]._Find_next(i))tmp[am[j][a]].set(pm[j][i]);
 for(int a=0;a<8;a++)observed[a]=tmp[a];
 ofstream f("safe");
 for(int g=0;g<30;g++)if(mult[g]){
 B b=caps[g];for(int i=0;i<4913;i++)for(int j=0;j<6;j++)if(!caps[g][pm[j][i]]){b.reset(i);break;}
 int total=0;B safe[9],cl[9];for(int a=0;a<9;a++){
 for(int i=observed[a]._Find_first();i<4913;i=observed[a]._Find_next(i))
 if((comp[i]&shortcut[a]&~b).none())safe[a].set(i);
 cl[a]=closure(safe[a]);}
 f<<g;for(int a=0;a<9;a++){
 B mx=safe[a];for(int i=cl[a]._Find_first();i<4913;i=cl[a]._Find_next(i))
 for(int h=0;h<3;h++)for(int j:nxt[h][i])if(j>=0)mx.reset(j);
 for(int h=0;h<8;h++)if(h!=a&&(a==8||!(h&~a)))mx&=~cl[h];
 for(int i=mx._Find_first();i<4913;i=mx._Find_next(i)){f<<" "<<a*4913+i;total++;}
 }
 f<<"\n";cout<<"pool "<<g<<" ordered "<<6*mult[g]<<" shared contexts "<<b.count()<<" maximal safe states "<<total<<endl;
 }
}
'''
with tempfile.TemporaryDirectory(dir=".") as d:
    p=Path(d);(p/"go.cpp").write_text(gen+prof+main)
    subprocess.run(["g++","-std=c++17","-O3","go.cpp","-o","go"],cwd=p,check=True)
    subprocess.run(["./go"],cwd=p,input="""14 28 76 515 1027 4129 2128 8226 3584 14336 1156 648 416 8464 4416
18 50 131077 74 16404 65545 8257 32804 26624 45056 99328 133632 132224 82176 416 4232 832 4624 3074
""",text=True,check=True,timeout=210)
    rows={r[0]:r[1:] for l in (p/"safe").read_text().splitlines() if (r:=list(map(int,l.split())))}
# Store only permutation orbit representatives of each pool. The pools and
# the clearance/shortcut dominance comparison are permutation invariant.
per=list(permutations(range(3)))
def orbit(v):
    a,i=divmod(v,4913)
    t=[i//289,i//17%17,i%17]
    return {(8 if a==8 else sum((a>>p[h]&1)<<h for h in range(3)))*4913+
            289*t[p[0]]+17*t[p[1]]+t[p[2]] for p in per}
words=[]
for g,V in rows.items():
    V=set(V);reps=[]
    while V:
        x=min(V);o=orbit(x);assert o<=V
        reps.append(x);V-=o
    words += [g,len(reps),*reps]
blob=base64.b85encode(zlib.compress(struct.pack("<%dH"%len(words),*words),9)).decode()
print("SAFE_ORBITS length",len(blob),flush=True)
if len(blob)<13000:print("SAFE_ORBITS",blob,flush=True)

P=nx.petersen_graph()
N=[sorted(P[i]) for i in P]
def state(t):
    if t<12:return t//6,1+t%6//3,1+t%3
    if t<15:return 2,0,t-11
    return 3,t-14,0
rows[-1]=[8*4913+(289+17+1)*t for t in (5,11,14,16)]
def build(tags):
    ids=IDPool();f=[];tags=tuple(sorted(tags))
    for i in P:
        for j in range(3):
            for t in range(17):
                q=ids.id(("port",i,j,t));s,c,d=state(t)
                if s<2:f.append([-q,ids.id((i,j,0,s))])
                for h,y in ((1,c),(2,d)):
                    for e in range(y,h+1):f.append([-q,ids.id((i,j,h,e))])
        for a in range(9):
            q=ids.id(("mask",i,a))
            for j in range(3):
                if a==8:f.append([-q,ids.id(("len0",i,j))])
                if a==8 or a>>j&1:f.append([-q,ids.id(("len1",i,j))])
        for v in set().union(*(rows[tag] for tag in tags)):
            a,z=divmod(v,4913);q=ids.id(("profile",i,v))
            f.append([-q,ids.id(("mask",i,a))])
            for j,w in enumerate((289,17,1)):
                f.append([-q,ids.id(("port",i,j,z//w%17))])
        for tag in tags:
            f.append([-ids.id(("tag",i,tag))]+[ids.id(("profile",i,v)) for v in rows[tag]])
    for i,j in P.edges:
        for t in (0,1):f.append([-ids.id((i,N[i].index(j),0,t)),-ids.id((j,N[j].index(i),0,t))])
    for u in P:
        def paths(path):
            v=path[-1];joins=len(path)-1
            if joins and u<v:
                left=N[u].index(path[1]);right=N[v].index(path[-2])
                mid=[(y,3-N[y].index(x)-N[y].index(z)) for x,y,z in zip(path,path[1:],path[2:])]
                for inner in product((0,1),repeat=len(mid)):
                    ell=joins+sum(inner)
                    if ell>3:continue
                    guard=[-ids.id(("len1" if e else "len0",i,j)) for (i,j),e in zip(mid,inner)]
                    for h,r in ((1,2),(2,3)):
                        for t in range(r-ell+1):
                            f.append(guard+[-ids.id((u,left,h,t)),-ids.id((v,right,h,r-ell-t))])
            if joins<3:
                for w in N[v]:
                    if w not in path:paths(path+[w])
        paths([u])
    return Solver(name="g4",bootstrap_with=f),ids
auto=list(nx.algorithms.isomorphism.GraphMatcher(P,P).isomorphisms_iter())
seen=set();orbits=[]
for k in range(1,11):
    for S in combinations(range(10),k):
        if S not in seen:
            seen.update(tuple(sorted(h[v] for v in S)) for h in auto)
            orbits.append(S)
for tag in range(9):
    if tag not in rows:continue
    solver,ids=build({-1,tag})
    with solver:
        assert not solver.solve(assumptions=[ids.id(("tag",v,-1)) for v in P])
        fail=[S for S in orbits if not solver.solve(assumptions=[ids.id(("tag",v,tag if v in S else -1)) for v in P])]
    print("prototype pool",tag,"certified subset orbits",len(orbits)-len(fail),"/",len(orbits),
          "failures by size",dict(sorted(Counter(map(len,fail)).items())),flush=True)
```
