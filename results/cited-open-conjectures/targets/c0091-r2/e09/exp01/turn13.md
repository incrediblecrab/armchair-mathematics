```python
import itertools, subprocess, tempfile, time, zlib, base64, struct
from pathlib import Path
from array import array
from collections import Counter

def canon(t):
    m={c:i for i,c in enumerate(dict.fromkeys(t))}
    return tuple(m[c] for c in t)
D=list(itertools.permutations(range(4),2)); di={v:i for i,v in enumerate(D)}
states=sorted({canon(t) for t in itertools.product(range(6),repeat=6) if all(t[i]!=t[i+1] for i in (0,2,4))})
ids={t:i for i,t in enumerate(states)}
opts=[int(x,16) for x in "182 300180603000000 14000000000064040 18003000000000000000 180160000000000000 800080800000 20050010210c30 1400c005000000382".split()]
words={};lut=array("H")
for w in itertools.product(range(12),repeat=5):
    t=canon(tuple(c for j in w for c in D[j]))
    q=tuple(di[t[i:i+2]] for i in range(0,10,2))
    lut.append(words.setdefault(q,len(words)))
assert len(words)==10376
src=r'''
#include <bits/stdc++.h>
using namespace std;
using L=uint64_t;using U=uint16_t;using Mat=array<U,12>;using V=vector<int>;
constexpr int W=10376,N=32768,K=(W+63)/64;using F=array<L,K>;
Mat T[12][8];int rev_[12],sz[N],freq[W];U lut[248832];F rows[N];
vector<array<int,5>> words;
Mat mul(const Mat&a,const Mat&b){Mat r{};for(int i=0;i<12;i++){int t=a[i];while(t){r[i]|=b[__builtin_ctz(t)];t&=t-1;}}return r;}
Mat tr(const Mat&a){Mat b{};for(int i=0;i<12;i++){int t=a[i];while(t){b[__builtin_ctz(t)]|=1<<i;t&=t-1;}}return b;}
bool hit(const Mat&a,const Mat&b){for(int i=0;i<12;i++)if(a[i]&b[i])return true;return false;}
using P2=array<Mat,64>;using P3=array<Mat,512>;map<array<int,2>,P2> two_;map<array<int,3>,P3> three_;
const P2&two(int a,int b){auto [it,f]=two_.try_emplace({a,b});if(f)for(int i=0;i<8;i++)for(int j=0;j<8;j++)it->second[8*i+j]=mul(T[a][i],T[b][j]);return it->second;}
const P3&three(int a,int b,int c){auto [it,f]=three_.try_emplace({a,b,c});if(f){auto&x=two(a,b);for(int i=0;i<64;i++)for(int j=0;j<8;j++)it->second[8*i+j]=tr(mul(x[i],T[c][j]));}return it->second;}
U leaf[8][12][12];int li[8][12][12];vector<U> ls;vector<vector<U>> pred[8];
void init(){ifstream f("tables");for(auto&j:rev_)f>>j;for(int m=0;m<8;m++)for(int i=0;i<12;i++)for(int j=0;j<12;j++)for(int k=0;k<12;k++){int t;f>>t;if(t){T[k][m][rev_[i]]|=1<<j;leaf[m][rev_[j]][rev_[k]]|=1<<rev_[i];}}
 ifstream wf("words");array<int,5>w;while(wf>>w[0]){for(int j=1;j<5;j++)wf>>w[j];words.push_back(w);}ifstream lf("lookup",ios::binary);lf.read((char*)lut,sizeof(lut));if(!lf||words.size()!=W)abort();
 for(int h=0;h<W;h++){auto w=words[h];auto&a=two(w[0],w[1]);auto&b=three(w[2],w[3],w[4]);int n=0;for(auto&x:a)for(auto&y:b){if(hit(x,y)){rows[n][h/64]|=1ULL<<(h%64);sz[n]++;freq[h]++;}n++;}}
 for(auto&r:leaf)for(auto&s:r)for(U t:s)ls.push_back(t);sort(ls.begin(),ls.end());ls.erase(unique(ls.begin(),ls.end()),ls.end());
 for(int m=0;m<8;m++){for(int a=0;a<12;a++)for(int b=0;b<12;b++)li[m][a][b]=lower_bound(ls.begin(),ls.end(),leaf[m][a][b])-ls.begin();
 pred[m].assign(ls.size(),vector<U>(ls.size()));for(int i=0;i<int(ls.size());i++)for(int j=0;j<int(ls.size());j++){int s=ls[i];while(s){int u=__builtin_ctz(s);s&=s-1;int t=ls[j];while(t){int v=__builtin_ctz(t);t&=t-1;for(int z=0;z<12;z++)if(T[z][m][rev_[u]]&(1<<v))pred[m][i][j]|=1<<z;}}}}}
bool sub(const F&a,const F&b){for(int k=0;k<K;k++)if(a[k]&~b[k])return false;return true;}
V minimal(){V order(N),ans; iota(order.begin(),order.end(),0);sort(order.begin(),order.end(),[](int a,int b){return tie(sz[a],a)<tie(sz[b],b);});vector<V> by(W);
 for(int r:order){bool done=false;for(int k=0;k<K&&!done;k++){L a=rows[r][k];while(a&&!done){int j=64*k+__builtin_ctzll(a);a&=a-1;for(int s:by[j])if(sub(rows[s],rows[r])){done=true;break;}}}
 if(!done){int z=-1;for(int i=0;i<W;i++)if((rows[r][i/64]>>(i%64)&1)&&(z<0||freq[i]<freq[z]))z=i;by[z].push_back(r);ans.push_back(r);}}return ans;}
int word(int a,int b,int c,int d,int e){return lut[(((a*12+b)*12+c)*12+d)*12+e];}
struct Cand{U j;unsigned char a,b,c;};
vector<Cand>cand[W];vector<L> acc[W],deny_[W];int Q,H,stamp[W],epoch;V prior;
void prepare(const V& mins){H=mins.size();Q=(H+63)/64;
 for(int h=0;h<W;h++){acc[h].assign(Q,0);deny_[h].resize(Q);for(int j=0;j<H;j++)if(rows[mins[j]][h/64]>>(h%64)&1)acc[h][j/64]|=1ULL<<(j%64);}
 V f(W);for(int i=0;i<W;i++)for(L z:acc[i])f[i]+=__builtin_popcountll(z);
 for(int h=0;h<W;h++){auto w=words[h];auto&v=cand[h];for(int a=0;a<12;a++)for(int b=0;b<12;b++)for(int c=0;c<12;c++){int j=word(a,b,rev_[w[2]],c,rev_[w[4]]);if(f[j])v.push_back({U(j),(unsigned char)a,(unsigned char)c,(unsigned char)b});}
 sort(v.begin(),v.end(),[&](auto x,auto y){return f[x.j]>f[y.j];});}
 vector<double>gain(W);for(int h=0;h<W;h++)for(int j=0;j<H;j++)if(acc[h][j/64]>>(j%64)&1)gain[h]+=1./sz[mins[j]];
 prior.resize(W);iota(prior.begin(),prior.end(),0);sort(prior.begin(),prior.end(),[&](int a,int b){return gain[a]>gain[b];});}
void eval(int h,const array<int,4>&m){if(stamp[h]==epoch)return;stamp[h]=epoch;
 auto w=words[h];auto&d=deny_[h];fill(d.begin(),d.end(),~0ULL);if(H%64)d.back()=(1ULL<<(H%64))-1;
 auto*p=li[m[1]][w[0]];auto*q=li[m[2]][w[1]];auto*z=leaf[m[3]][w[3]];auto&mat=pred[m[0]];
 int active[512];iota(active,active+Q,0);int n=Q;for(auto v:cand[h]){if(!(mat[p[v.a]][q[v.b]]&z[v.c]))continue;
 auto&s=acc[v.j];int t=0;for(int j=0;j<n;j++){int k=active[j];if((d[k]&=~s[k]))active[t++]=k;}n=t;if(!n)break;}}
struct Node{int a=-1,b=-1,r=-1;V probes;};vector<Node>tree;vector<pair<int,int>> misses;
int build(V v){int nd=tree.size();tree.emplace_back();F common=rows[v[0]];for(int r:v)for(int j=0;j<K;j++)common[j]&=rows[r][j];
 for(int h:prior)if(common[h/64]>>(h%64)&1){tree[nd].probes.push_back(h);if(v.size()>1&&tree[nd].probes.size()==40)break;}
 if(v.size()==1){tree[nd].r=v[0];return nd;}int best=-1,score=0,iter=0;for(int h:prior){if(common[h/64]>>(h%64)&1)continue;int n=0;for(int r:v)n+=rows[r][h/64]>>(h%64)&1;int k=min<int>(n,v.size()-n);if(k>score)score=k,best=h;if(k*2>=int(v.size())-1||(++iter>=96&&score))break;}
 if(best<0)abort();V a,b;for(int r:v)((rows[r][best/64]>>(best%64)&1)?a:b).push_back(r);
 int x=build(move(a)),y=build(move(b));tree[nd].a=x;tree[nd].b=y;return nd;}
void visit(int nd,const vector<L>&pending,const array<int,4>&m,const V&mins){auto&node=tree[nd];vector<L>rem=pending;int n=0,act[512];
 for(int i=0;i<Q;i++)if(rem[i])act[n++]=i;for(int h:node.probes){
 eval(h,m);auto&v=deny_[h];int t=0;for(int j=0;j<n;j++){int k=act[j];if((rem[k]&=v[k]))act[t++]=k;}n=t;if(!n)return;}
 if(node.r<0){visit(node.a,rem,m,mins);visit(node.b,rem,m,mins);}
 else for(int j=0;j<n;j++){int k=act[j];L b=rem[k];while(b){int v=64*k+__builtin_ctzll(b);b&=b-1;misses.emplace_back(node.r,mins[v]);}}}
int main(){init();auto mins=minimal();if(mins.size()!=16796)abort();prepare(mins);build(mins);vector<L> all(Q,~0ULL);if(H%64)all.back()=(1ULL<<(H%64))-1;
 vector<array<int,4>>cs;for(int i=0;i<4096;i++){array<int,4>m;int z=i;for(int j=3;j>=0;j--)m[j]=z%8,z/=8;cs.push_back(m);}
 sort(cs.begin(),cs.end(),[](auto a,auto b){auto s=[](auto v){return make_pair(count(v.begin(),v.end(),0),count(v.begin(),v.end(),1));};return s(a)!=s(b)?s(a)>s(b):a<b;});
 for(int i=960;i<4096;i++){auto m=cs[i];epoch=i+1;misses.clear();visit(0,all,m,mins);
 if(!misses.empty()){int c=0;for(int x:m)c=8*c+x;sort(misses.begin(),misses.end());for(auto [a,b]:misses)cout<<"M "<<c<<" "<<a<<" "<<b<<"\n";cout.flush();}
 if((i+1)%64==0)cout<<"P "<<i+1<<endl;}}
'''
# The previous pass printed every minimum-pair rejection strictly before
# claw index 960. Recover all later pairs without truncation, to refine
# actual shore domains rather than mistake artificial cores for gadgets.
early="""0000 0 0
0002 2925 2925
0020 2925 2925
0300 23400 23400
0500 23144 23400
0022 2925 2925
0052 15085 23085
0055 20845 20523
0202 2925 2925
0220 2925 2925
0302 2925 2925
0320 2925 2925
3020 15213 23085
3050 15085 23085
0222 2925 2925
0322 2925 2925
0355 23365 23400
0455 23085 22253
0545 23085 2925"""
with tempfile.TemporaryDirectory(dir=".") as d:
    p=Path(d);(p/"s.cpp").write_text(src)
    subprocess.run(["g++","-march=native","-O3","-std=c++17","s.cpp","-o","run"],cwd=p,check=True)
    (p/"lookup").write_bytes(lut.tobytes())
    (p/"words").write_text("\n".join(" ".join(map(str,w)) for w in words))
    with (p/"tables").open("w") as f:
        print(*(di[d[::-1]] for d in D),file=f)
        for m in opts:print(*(int(bool(m&(1<<ids[canon(a+b+c)]))) for a,b,c in itertools.product(D,repeat=3)),file=f)
    t0=time.monotonic()
    try:out=subprocess.run(["./run"],cwd=p,check=True,text=True,capture_output=True,timeout=275).stdout
    except subprocess.TimeoutExpired as e:out=(e.stdout or b"").decode()
    hits=[(int(c,8),int(a),int(b)) for c,a,b in (s.split() for s in early.splitlines())]
    for s in out.splitlines():
        if s.startswith("M "):hits.append(tuple(map(int,s.split()[1:])))
    pr=[int(s.split()[1]) for s in out.splitlines() if s.startswith("P ")]
    print("complete claw prefix",max(pr,default=960),"seconds",round(time.monotonic()-t0,1),"minimum-pair exceptions",len(hits))
    print("claw histogram",{format(c,"04o"):n for c,n in sorted(Counter(c for c,a,b in hits).items())})
    raw=b"".join(struct.pack("<HHH",c,a,b) for c,a,b in sorted(hits))
    print("exception-transfer",base64.b64encode(zlib.compress(raw,9)).decode())
```
