```python
import itertools, subprocess, tempfile
from pathlib import Path
from array import array

def canon(t):
    m={c:i for i,c in enumerate(dict.fromkeys(t))}
    return tuple(m[c] for c in t)
D=list(itertools.permutations(range(4),2)); di={v:i for i,v in enumerate(D)}
states=sorted({canon(t) for t in itertools.product(range(6),repeat=6) if all(t[i]!=t[i+1] for i in (0,2,4))})
ids={t:i for i,t in enumerate(states)}
opts=[int(x,16) for x in "182 300180603000000 14000000000064040 18003000000000000000 180160000000000000 800080800000 20050010210c30 1400c005000000382".split()]
words={};lut=[]
for w in itertools.product(range(12),repeat=5):
    t=canon(tuple(c for j in w for c in D[j]))
    q=tuple(di[t[i:i+2]] for i in range(0,10,2))
    lut.append(words.setdefault(q,len(words)))
assert len(words)==10376
src=r'''
#include <bits/stdc++.h>
using namespace std;using U=uint16_t;using L=uint64_t;using Mat=array<U,12>;using V=vector<int>;
constexpr int W=10376,N=32768,K=(W+63)/64;using F=array<L,K>;
Mat T[12][8];int rev_[12],lookup_[248832],sz[N],freq[W],wit[N],rnk[W];
F rows[N];vector<array<int,5>> words;
Mat mul(const Mat&a,const Mat&b){Mat r{};for(int i=0;i<12;i++){int t=a[i];while(t){r[i]|=b[__builtin_ctz(t)];t&=t-1;}}return r;}
Mat transpose(const Mat&a){Mat b{};for(int i=0;i<12;i++){int t=a[i];while(t){b[__builtin_ctz(t)]|=1<<i;t&=t-1;}}return b;}
bool hit(const Mat&a,const Mat&bt){for(int i=0;i<12;i++)if(a[i]&bt[i])return true;return false;}
using P2=array<Mat,64>;using P3=array<Mat,512>;map<array<int,2>,P2> two_;map<array<int,3>,P3> three_;
const P2&two(int a,int b){auto [it,f]=two_.try_emplace({a,b});if(f)for(int i=0;i<8;i++)for(int j=0;j<8;j++)it->second[8*i+j]=mul(T[a][i],T[b][j]);return it->second;}
const P3&three(int a,int b,int c){auto [it,f]=three_.try_emplace({a,b,c});if(f){auto&x=two(a,b);for(int i=0;i<64;i++)for(int j=0;j<8;j++)it->second[8*i+j]=transpose(mul(x[i],T[c][j]));}return it->second;}
U leaf[8][12][12];int li[8][12][12];vector<U> ls;vector<vector<U>> pred[8];
void init(){ifstream f("tables");for(auto&j:rev_)f>>j;for(int m=0;m<8;m++)for(int i=0;i<12;i++)for(int j=0;j<12;j++)for(int k=0;k<12;k++){int t;f>>t;if(t){T[k][m][rev_[i]]|=1<<j;leaf[m][rev_[j]][rev_[k]]|=1<<rev_[i];}}
 ifstream wf("words");array<int,5>w;while(wf>>w[0]){for(int j=1;j<5;j++)wf>>w[j];words.push_back(w);}ifstream lf("lookup",ios::binary);lf.read((char*)lookup_,sizeof(lookup_));if(!lf)abort();
 for(int h=0;h<W;h++){auto w=words[h];auto&a=two(w[0],w[1]);auto&b=three(w[2],w[3],w[4]);int n=0;for(auto&x:a)for(auto&y:b){if(hit(x,y)){rows[n][h/64]|=1ULL<<(h%64);sz[n]++;freq[h]++;}n++;}}
 for(auto&r:leaf)for(auto&s:r)for(U t:s)ls.push_back(t);sort(ls.begin(),ls.end());ls.erase(unique(ls.begin(),ls.end()),ls.end());
 for(int m=0;m<8;m++){for(int a=0;a<12;a++)for(int b=0;b<12;b++)li[m][a][b]=lower_bound(ls.begin(),ls.end(),leaf[m][a][b])-ls.begin();
 pred[m].assign(ls.size(),vector<U>(ls.size()));for(int i=0;i<int(ls.size());i++)for(int j=0;j<int(ls.size());j++){int s=ls[i];while(s){int u=__builtin_ctz(s);s&=s-1;int t=ls[j];while(t){int v=__builtin_ctz(t);t&=t-1;for(int z=0;z<12;z++)if(T[z][m][rev_[u]]&(1<<v))pred[m][i][j]|=1<<z;}}}}
}
bool subset(const F&a,const F&b){for(int i=0;i<K;i++)if(a[i]&~b[i])return false;return true;}
V antichain(){V order(N),best; iota(order.begin(),order.end(),0);sort(order.begin(),order.end(),[](int a,int b){return tie(sz[a],a)<tie(sz[b],b);});
 vector<V>by(W);for(int r:order){bool done=false;for(int k=0;k<K&&!done;k++){L a=rows[r][k];while(a&&!done){int j=64*k+__builtin_ctzll(a);a&=a-1;for(int s:by[j])if(sz[s]<=sz[r]&&subset(rows[s],rows[r])){done=true;wit[r]=s;break;}}}
 if(!done){int z=-1;for(int i=0;i<W;i++)if((rows[r][i/64]>>(i%64)&1)&&(z<0||freq[i]<freq[z]))z=i;by[z].push_back(r);best.push_back(r);wit[r]=r;}}
 map<int,int>h;for(int r:best){int t=r,k=0;for(int i=0;i<5;i++){k+=!!(t%8);t/=8;}h[k]++;}cout<<"true minimal pentagon projections "<<best.size()<<" by nonbare sites";for(auto [k,v]:h)cout<<" "<<k<<":"<<v;cout<<endl;return best;}
int word(int a,int b,int c,int d,int e){return lookup_[(((a*12+b)*12+c)*12+d)*12+e];}
struct Cand{short j;unsigned char a,b,c;};
vector<Cand>cand[W];vector<L> acc[W],deny_[W];
int Q;vector<short>alen;vector<int>prior;
void prepare(const V& mins){int H=mins.size();Q=(H+63)/64;
 for(int h=0;h<W;h++){acc[h].assign(Q,0);deny_[h].resize(Q);for(int j=0;j<H;j++)if(rows[mins[j]][h/64]>>(h%64)&1)acc[h][j/64]|=1ULL<<(j%64);}
 V f(W);for(int i=0;i<W;i++)for(L z:acc[i])f[i]+=__builtin_popcountll(z);
 for(int h=0;h<W;h++){auto w=words[h];auto&v=cand[h];for(int a=0;a<12;a++)for(int b=0;b<12;b++)for(int c=0;c<12;c++){int j=word(a,b,rev_[w[2]],c,rev_[w[4]]);if(f[j])v.push_back({(short)j,(unsigned char)a,(unsigned char)c,(unsigned char)b});}
 sort(v.begin(),v.end(),[&](auto x,auto y){return f[x.j]>f[y.j];});}
 // Common first words generate shared response computations. Pick on a
 // logarithmic scale so sparse projections receive early witnesses too.
 vector<double>gain(W);for(int h=0;h<W;h++){for(int j=0;j<H;j++)if(acc[h][j/64]>>(j%64)&1)gain[h]+=1./sz[mins[j]];}
 prior.resize(W);iota(prior.begin(),prior.end(),0);sort(prior.begin(),prior.end(),[&](int a,int b){return gain[a]>gain[b];});
 for(int j=0;j<W;j++)rnk[prior[j]]=j;alen.resize(W);
 cout<<"working pentagon pairs "<<(long long)H*H<<" claw leaf transfer masks "<<ls.size()<<endl;}
int epoch,stamp[W];size_t neval;
void eval(int h,const array<int,4>&m,int H){if(stamp[h]==epoch)return;stamp[h]=epoch;neval++;
 auto w=words[h];auto&d=deny_[h];fill(d.begin(),d.end(),~0ULL);if(H%64)d.back()=(1ULL<<(H%64))-1;
 auto*p=li[m[1]][w[0]];auto*q=li[m[2]][w[1]];auto*z=leaf[m[3]][w[3]];auto&mat=pred[m[0]];
 int active[512];iota(active,active+Q,0);int n=Q;for(auto v:cand[h]){if(!(mat[p[v.a]][q[v.b]]&z[v.c]))continue;
 auto&s=acc[v.j];int t=0;for(int j=0;j<n;j++){int k=active[j];if((d[k]&=~s[k]))active[t++]=k;}n=t;if(!n)break;}int c=0;for(int j=0;j<n;j++)c+=__builtin_popcountll(d[active[j]]);alen[h]=c;}
struct Node{int a=-1,b=-1,r=-1;V probes;};
vector<Node>tree;vector<int>work;vector<array<int,3>> misses;
int build(V v,int depth){int nd=tree.size();tree.emplace_back();F common=rows[v[0]];for(int r:v)for(int j=0;j<K;j++)common[j]&=rows[r][j];
 for(int h:prior)if(common[h/64]>>(h%64)&1){tree[nd].probes.push_back(h);if(v.size()>1&&tree[nd].probes.size()==40)break;}
 if(v.size()==1){tree[nd].r=v[0];return nd;}
 int best=-1,score=0,iter=0;for(int h:prior){if(common[h/64]>>(h%64)&1)continue;int n=0;for(int r:v)n+=rows[r][h/64]>>(h%64)&1;int k=min<int>(n,v.size()-n);if(k>score)score=k,best=h;
 if(k*2>=int(v.size())-1||(++iter>=96&&score))break;}
 if(best<0)abort();V a,b;for(int r:v)((rows[r][best/64]>>(best%64)&1)?a:b).push_back(r);
 int x=build(move(a),depth+1),y=build(move(b),depth+1);tree[nd].a=x;tree[nd].b=y;return nd;}
void visit(int nd,const vector<L>&pending,const array<int,4>&m,const V&mins){auto&node=tree[nd];vector<L>rem=pending;int n=0,act[512];
 for(int i=0;i<Q;i++)if(rem[i])act[n++]=i;for(int h:node.probes){
 eval(h,m,mins.size());auto&v=deny_[h];int t=0;for(int j=0;j<n;j++){int k=act[j];if((rem[k]&=v[k]))act[t++]=k;}n=t;if(!n)return;}
 if(node.r<0){visit(node.a,rem,m,mins);visit(node.b,rem,m,mins);}
 else for(int j=0;j<n;j++){int k=act[j];L b=rem[k];while(b){int v=64*k+__builtin_ctzll(b);b&=b-1;misses.push_back({node.r,mins[v],epoch});}}}
int main(int argc,char**argv){init();auto mins=antichain();prepare(mins);build(mins,0);cout<<"classification nodes "<<tree.size()<<endl;
 vector<L> all(Q,~0ULL);if(mins.size()%64)all.back()=(1ULL<<(mins.size()%64))-1;
 vector<array<int,4>>cs;for(int i=0;i<4096;i++){array<int,4>m;int z=i;for(int j=3;j>=0;j--)m[j]=z%8,z/=8;cs.push_back(m);}
 sort(cs.begin(),cs.end(),[](auto a,auto b){auto s=[](auto v){return make_pair(count(v.begin(),v.end(),0),count(v.begin(),v.end(),1));};return s(a)!=s(b)?s(a)>s(b):a<b;});
 int lo=atoi(argv[1]),hi=atoi(argv[2]),bad=0;size_t total=0;auto t0=chrono::steady_clock::now();
 for(int i=lo;i<hi;i++){auto m=cs[i];epoch=i+1;neval=0;misses.clear();visit(0,all,m,mins);total+=neval;
 if(!misses.empty()){bad+=misses.size();cout<<"M "<<i<<" ";for(int x:m)cout<<x;cout<<" "<<misses.size();for(int j=0;j<min<int>(4,misses.size());j++)cout<<" "<<misses[j][0]<<":"<<misses[j][1];cout<<endl;}
 if(i==lo||(i+1)%64==0||i+1==hi)cout<<"prefix "<<i+1<<" misses "<<bad<<" evaluated "<<total<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t0).count()<<endl;}}
'''
with tempfile.TemporaryDirectory(dir=".") as d:
    p=Path(d);(p/"s.cpp").write_text(src)
    subprocess.run(["g++","-march=native","-O3","-std=c++17","s.cpp","-o","run"],cwd=p,check=True)
    (p/"lookup").write_bytes(array("i",lut).tobytes())
    (p/"words").write_text("\n".join(" ".join(map(str,w)) for w in words))
    with (p/"tables").open("w") as f:
        print(*(di[d[::-1]] for d in D),file=f)
        for m in opts:print(*(int(bool(m&(1<<ids[canon(a+b+c)]))) for a,b,c in itertools.product(D,repeat=3)),file=f)
    try:out=subprocess.run(["./run","0","4096"],cwd=p,check=True,text=True,capture_output=True,timeout=265).stdout
    except subprocess.TimeoutExpired as e:out=(e.stdout or b"").decode()
    lines=out.splitlines();miss=[x for x in lines if x.startswith("M ")]
    print(*lines[:8],sep="\n")
    print("last progress",*[x for x in lines if x.startswith("prefix")][-3:],sep="\n")
    print("claws with a missed minimal pair",len(miss),"first",*miss[:20],sep="\n")
```
