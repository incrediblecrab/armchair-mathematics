```python
from pathlib import Path
from tempfile import TemporaryDirectory
from collections import Counter
import itertools, subprocess, random, struct, time
import networkx as nx

# Choose (3,3) centers BEFORE committing to the (4,2) owners.
# Replacing the five deleted-point four-cycles by their common five-cycle
# changes the virtual (4,2) layer counts by an even number on every triangle:
# deleting two prescribed points has two possible orders. The five actual
# (3,2) hits therefore give the entire parity change.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <numeric>
#include <random>
#include <set>
#include <vector>
using namespace std; using P=uint64_t;
const P I=0xfedcba9876543210ULL;
int im(P x,int i){return (x>>(4*i))&15;}
P sw(P x,int i,int j){P a=im(x,i)^im(x,j);return x^(a<<(4*i))^(a<<(4*j));}
P mul(P x,P y){P z=0;for(int i=0;i<16;i++)z|=P(im(y,im(x,i)))<<(4*i);return z;}
P iv(P x){P z=0;for(int i=0;i<16;i++)z|=P(i)<<(4*im(x,i));return z;}
P cy(vector<int>a){P z=I;for(unsigned i=0;i<a.size();i++)z^=P(a[i]^a[(i+1)%a.size()])<<(4*a[i]);return z;}
int ty(P x){int vis=0,k=0;for(int i=0;i<16;i++)if(!(vis>>i&1)){int j=i,l=0;
do{vis|=1<<j;j=im(x,j);l++;}while(j!=i);if(l>5)return -1;if(l>1)k+=1<<(3*(l-2));}return k;}
enum{F5=512,F42=65,F33=16,F322=10,F2222=4};
vector<pair<int,int>> E;int em[120],eid[16][16];
struct Tr{P x;int mask;};vector<Tr>A;
int outer(P z){for(int i=0;i<16;i++){int j=im(z,i);if(j>i&&im(z,j)==i)return eid[i][j];}return -1;}
struct Hits{
 static const int N=1<<22;vector<P> K=vector<P>(N),V=vector<P>(N);int size=0;
 int home(P z){z^=z>>30;z*=0xbf58476d1ce4e5b9ULL;z^=z>>27;return (z*0x94d049bb133111ebULL)>>42;}
 int pos(P x){int i=home(x);while(K[i]&&K[i]!=x)i=(i+1)&(N-1);return i;}
 P get(P x){return V[pos(x)];}
 void put(P x,P y){int i=pos(x);assert(!K[i]);K[i]=x;V[i]=y;size++;}
 void erase(P x){int i=pos(x);assert(K[i]);int j=i;
 for(;;){j=(j+1)&(N-1);if(!K[j])break;int h=home(K[j]);if(((i-h)&(N-1))<((j-h)&(N-1))){K[i]=K[j];V[i]=V[j];i=j;}}
 K[i]=V[i]=0;size--;}
};
struct Row{P x;int r,m;};
struct Run{
 int b;mt19937 g;P q,qi;set<P>C,F;Hits H;vector<Row>rows;
 Run(int b,P p):b(b),g(16900+b),q(p),qi(iv(p)){}
 P act(P x,int r){return r?mul(x,q):x;}P rel(P x,int r){return r?mul(x,qi):x;}
 bool legal(P x,P ignore=0){for(auto [i,j]:E){P y=H.get(sw(x,i,j));if(y&&y!=ignore)return false;}return true;}
 void add(P x){assert(C.insert(x).second);for(auto [i,j]:E)H.put(sw(x,i,j),x);}
 void del(P x){assert(C.erase(x));for(auto [i,j]:E)H.erase(sw(x,i,j));}
 void five(){add(I);add(q);int n[2]={ty(q)==F5,ty(qi)==F5};
 vector<int>v(16);iota(v.begin(),v.end(),0);
 for(int k=0;n[0]<910||n[1]<910;k++){assert(k<300000);
 int r=n[0]==910?1:n[1]==910?0:k%2;shuffle(v.begin(),v.end(),g);
 P x=act(cy({v[0],v[1],v[2],v[3],v[4]}),r);int t=ty(rel(x,1-r))==F5;
 if(n[1-r]+t>910||!legal(x))continue;add(x);n[r]++;n[1-r]+=t;}}
 bool threes(int r){
 vector<int> goal(1120),have(1120),ord(1120);int n=0;
 for(P x:C)n+=ty(rel(x,r))==F33;
 for(int a=0;a<1120;a++){int h=0;
 for(int e=0;e<120;e++)if(!(em[e]&A[a].mask)){auto [i,j]=E[e];P y=H.get(act(sw(A[a].x,i,j),r));
 if(y){int t=ty(rel(y,r));h+=t==F5;have[a]+=t==F33;}}
 assert(have[a]%3==0);have[a]/=3;goal[a]=4+((1+h)%2);
 while(goal[a]<have[a])goal[a]+=2;}
 assert(accumulate(have.begin(),have.end(),0)==2*n);
 iota(ord.begin(),ord.end(),0);shuffle(ord.begin(),ord.end(),g);
 int d=5334-accumulate(goal.begin(),goal.end(),0);assert(d>=0&&d%2==0&&d/2<=1120);
 stable_sort(ord.begin(),ord.end(),[&](int a,int b){return goal[a]<goal[b];});
 for(int j=0;j<d/2;j++)goal[ord[j]]+=2;
 vector<int> st;for(int a:ord)for(int j=have[a];j<goal[a];j++)st.push_back(a);
 shuffle(st.begin(),st.end(),g);
 vector<pair<int,int>> own;
 auto key=[&](int a,int b){return act(A[a].x^A[b].x^I,r);};
 auto ok=[&](int a,int b){if(A[a].mask&A[b].mask)return false;P x=key(a,b);int t=ty(rel(x,1-r));return t!=F33&&t!=F5&&legal(x);};
 int changes=0,fail=0;
 while(!st.empty()){
 int a=st.back();st.pop_back();int j=g()%st.size(),b=st[j];swap(st[j],st.back());st.pop_back();
 if(ok(a,b)){add(key(a,b));own.emplace_back(a,b);continue;}
 bool done=false;
 if(own.size()>32)for(int k=0;k<700;k++){
 int z=g()%own.size();auto [u,v]=own[z];if(g()%2)swap(u,v);
 if((A[a].mask&A[u].mask)||(A[b].mask&A[v].mask)||a==v||b==u)continue;
 P old=key(u,v);del(old);
 if(ok(a,u)){P x=key(a,u);add(x);if(ok(b,v)){add(key(b,v));own[z]={a,u};own.emplace_back(b,v);done=true;changes++;break;}del(x);}
 add(old);}
 if(!done){st.push_back(a);st.push_back(b);shuffle(st.begin(),st.end(),g);if(++fail>5000)return false;}
 }
 printf("root %d exactly %zu+%d (3,3), degree-preserving switches %d\n",r,own.size(),n,changes);return true;}
 bool four(){
 F=C;for(int r:{0,1})for(int a=0;a<16;a++)for(int b=a+1;b<16;b++)
 for(int c=b+1;c<16;c++)for(int d=c+1;d<16;d++){vector<int>u={b,c,d};
 do{rows.push_back({act(cy({a,u[0],u[1],u[2]}),r),r,(1<<a)|(1<<b)|(1<<c)|(1<<d)});}while(next_permutation(u.begin(),u.end()));}
 vector<int>ord(120);iota(ord.begin(),ord.end(),0);
 for(int pass=0;pass<40;pass++){
 shuffle(rows.begin(),rows.end(),g);int miss=0,stuck=0;
 for(auto s:rows){if(H.get(s.x))continue;miss++;shuffle(ord.begin(),ord.end(),g);
 P best=0;vector<P> bb;int cost=4;
 for(int k:ord){if(em[k]&s.m)continue;auto [i,j]=E[k];P x=sw(s.x,i,j);int t=ty(rel(x,1-s.r));if(t==F5||t==F33)continue;
 vector<P> bad;bool ok=1;
 for(auto [u,v]:E){P y=H.get(sw(x,u,v));if(!y)continue;if(F.count(y)){ok=0;break;}
 if(find(bad.begin(),bad.end(),y)==bad.end())bad.push_back(y);if((int)bad.size()>=cost){ok=0;break;}}
 if(ok){bb=bad;best=x;cost=bad.size();if(!cost)break;}}
 if(best){for(P y:bb)del(y);add(best);}else stuck++;}
 if(pass<4||!miss)printf("four pass %d missing %d stuck %d\n",pass,miss,stuck);
 if(!miss)return true;if(stuck==miss)return false;}return false;}
 vector<int> loads(int r){vector<int>h(120);for(P x:C){P z=rel(x,r);int t=ty(z);
 if(t==F42)h[outer(z)]++;if(t==F5)for(int i=0;i<16;i++)if(im(z,i)!=i)h[eid[i][im(z,i)]]++;}return h;}
 bool tune(int r){auto h=loads(r);vector<int>ord(120);iota(ord.begin(),ord.end(),0);
 for(int pass=0;pass<45;pass++){
 vector<P>v(C.begin(),C.end());shuffle(v.begin(),v.end(),g);
 for(P x:v){if(F.count(x)||!C.count(x))continue;P z=rel(x,r);if(ty(z)!=F42)continue;
 int t=ty(rel(x,1-r));if(t==F5||t==F42||t==F33)continue;int e=outer(z);if(h[e]%3==1)continue;
 auto [i,j]=E[e];P s=sw(x,i,j),sr=sw(z,i,j);shuffle(ord.begin(),ord.end(),g);
 for(int f:ord){if(e==f||h[f]%3==1)continue;auto [a,b]=E[f];if(im(sr,a)!=a||im(sr,b)!=b)continue;
 P y=sw(s,a,b);int t=ty(rel(y,1-r));if(t==F5||t==F42||t==F33||!legal(y,x))continue;
 del(x);add(y);h[e]--;h[f]++;break;}}
 if(all_of(h.begin(),h.end(),[](int h){return h%3==1;}))return true;}return false;}
 void graphs(int r){
 FILE*out=fopen(("g"+to_string(b)+to_string(r)).c_str(),"wb");assert(out);
 auto W=[&](int x){uint16_t w=x;fwrite(&w,2,1,out);};
 int h1[120]={},h2[14400]={},faces=0,rem=0,odd=0;
 for(P x:C){P z=rel(x,r);int t=ty(z);if(t!=F42&&t!=F322)continue;
 for(auto [i,j]:E){P s=sw(z,i,j);if(ty(s)!=3)continue;
 vector<int>M;for(int k=0;k<16;k++)if(im(s,k)>k&&im(s,im(s,k))==k)M.push_back(eid[k][im(s,k)]);
 sort(M.begin(),M.end());assert(M.size()==3);faces++;for(int e:M)h1[e]++;
 for(int f:M)for(int e:M)if(e<f)h2[120*e+f]^=1;}}
 for(auto a:A){
 vector<int>v,L;for(int e=0;e<120;e++)if(!(em[e]&a.mask)){auto [i,j]=E[e];if(!H.get(act(sw(a.x,i,j),r)))v.push_back(e);}
 rem+=v.size();odd+=v.size()%2;
 for(int d=0;d<120;d++)if((em[d]&a.mask)==em[d]){h1[d]+=v.size()/2;
 for(int e:v)h2[120*min(d,e)+max(d,e)]^=1;}
 for(int e:v)for(int f:v)if(e<f&&!(em[e]&em[f])){
 auto [i,j]=E[e];auto [k,l]=E[f];P x=act(sw(sw(a.x,i,j),k,l),r);int t=ty(rel(x,1-r));
 if(t==F33||t==F322||t==F2222||t==F42||t==F5||!legal(x))continue;
 L.push_back(120*e+f);}
 W(v.size());for(int e:v)W(e);W(L.size());for(int ef:L)W(ef);}
 int nonzero=count(h2,h2+14400,1);W(nonzero);for(int i=0;i<14400;i++)if(h2[i])W(i);
 fclose(out);int bad=count_if(h1,h1+120,[](int z){return (3003-z)%3!=0;});
 printf("root %d remaining %d odd layers %d; j0 residual %d (mod4 %d), j1 bad %d, j2 odd target entries %d\n",
 r,rem,odd,120120-faces-3*(rem/2),(120120-faces-3*(rem/2))%4,bad,nonzero);
 assert(!odd&&!bad&&(120120-faces-3*(rem/2))%4==0);}
 void run(){five();if(!threes(0)||!threes(1)){puts("stub repair incomplete");return;}
 if(!four()){puts("frozen-seed four-cover incomplete");return;}
 if(!tune(0)||!tune(1)){puts("edge tuning incomplete");return;}
 for(auto s:rows)assert(H.get(s.x));assert(H.size==120*(int)C.size());
 printf("verified common seed %zu centers %d distinct products\n",C.size(),H.size);
 for(int r:{0,1})graphs(r);}
};
int main(){setbuf(stdout,nullptr);for(int i=0;i<16;i++)for(int j=i+1;j<16;j++){
 int k=E.size();em[k]=(1<<i)|(1<<j);eid[i][j]=eid[j][i]=k;E.emplace_back(i,j);}
 for(int i=0;i<16;i++)for(int j=i+1;j<16;j++)for(int k=j+1;k<16;k++)for(int rev:{0,1})
 A.push_back({rev?cy({i,k,j}):cy({i,j,k}),(1<<i)|(1<<j)|(1<<k)});
 for(int b:{0,1}){printf("BRANCH %d\n",b);Run s(b,b?sw(cy({0,1,2,3}),4,5):cy({0,1,2,3,4}));s.run();}}
'''
edges=list(itertools.combinations(range(16),2))
codes=[120*i+j for i,j in itertools.combinations(range(120),2) if set(edges[i]).isdisjoint(edges[j])]
index={code:i for i,code in enumerate(codes)}
def matchcuts(path):
    w=iter(memoryview(path.read_bytes()).cast('H'))
    def chunk(): return [next(w) for _ in range(next(w))]
    layers=[(chunk(),chunk()) for _ in range(1120)]
    target=sum(1<<index[c] for c in chunk())
    assert next(w,None) is None
    rng=random.Random(169)
    def ix(a,b): return index[min(a,b)*120+max(a,b)]
    matches=[]; defects=0; unmatched=0; nalt=0
    for v,L in layers:
        G=nx.Graph()
        G.add_nodes_from(v)
        rng.shuffle(L)
        G.add_edges_from(divmod(code,120) for code in L)
        M=sorted(tuple(sorted(e)) for e in nx.max_weight_matching(G,maxcardinality=True))
        defects+=2*len(M)!=len(v)
        unmatched+=len(v)-2*len(M)
        alt=[]
        for i,j in itertools.combinations(range(len(M)),2):
            a,b=M[i]; c,d=M[j]
            for u,vv in [(c,d),(d,c)]:
                if G.has_edge(a,u) and G.has_edge(b,vv):
                    col=sum(1<<ix(*e) for e in (M[i],M[j],(a,u),(b,vv)))
                    alt.append((i,j,col))
        matches.append((M,alt))
        nalt+=len(alt)
    print(path.name,"private-pair graphs: imperfect layers",defects,"unmatched",unmatched,
          "legal alternating quadrilaterals",nalt,flush=True)
    rhs=target
    for M,alt in matches:
        for a,b in M: rhs^=1<<ix(a,b)
    # Choose switches on disjoint matched edges within each layer. Any subset
    # is simultaneously realizable as matchings (not necessarily as a packing).
    basis={}
    support=0
    ns=0
    def reduce(x):
        while x and (k:=x.bit_length()) in basis: x^=basis[k]
        return x
    for M,alt in matches:
        rng.shuffle(alt)
        alt.sort(key=lambda t:(t[2]&~support).bit_count(),reverse=True)
        used=set()
        for i,j,z in alt:
            if i in used or j in used: continue
            t=reduce(z)
            if not t: continue
            basis[t.bit_length()]=t
            support|=z;used.update((i,j));ns+=1
    rem=reduce(rhs)
    print("disjoint switches",ns,"pair coordinates reached",support.bit_count(),
          "base j2 defects",rhs.bit_count(),"echelon remainder weight",rem.bit_count(),flush=True)
    for M,alt in matches:
        for _,_,col in alt:
            t=reduce(col)
            if t: basis[t.bit_length()]=t
        if len(basis)==5340: break
    print("overlapping-switch rank",len(basis),"j2 target in affine span",reduce(rhs)==0,flush=True)

with TemporaryDirectory() as tmp:
    p=Path(tmp)/"s.cpp"; p.write_text(src)
    subprocess.run(["g++","-O3","-std=c++17",str(p),"-o",str(p.with_suffix(""))],check=True)
    subprocess.run([str(p.with_suffix(""))],cwd=tmp,timeout=195,check=True)
    for f in sorted(Path(tmp).glob("g??")): matchcuts(f)
```
