```python
import itertools, subprocess, tempfile, time
from pathlib import Path
from array import array

def norm(t):
    m={c:i for i,c in enumerate(dict.fromkeys(t))}
    return tuple(m[c] for c in t)

D=list(itertools.permutations(range(4),2)); di={v:i for i,v in enumerate(D)}
R=[di[d[::-1]] for d in D]
S=sorted({norm(t) for t in itertools.product(range(6),repeat=6) if all(t[i]!=t[i+1] for i in (0,2,4))})
si={s:i for i,s in enumerate(S)}
cores=[int(x,16) for x in "182 300180603000000 14000000000064040 18003000000000000000 180160000000000000 800180800000 20050010210c30".split()]
H="300180603000000 1400a00300306d9eb 38e1c701f8f00000 14000a02d5035231c30 1dc03e01e87c05000000 181438e0c300d8f66c7c 1c1c38e18501b007dbf3 c18170afb57bb7a00382 1c1c30e1c70178f7f46c 1dc17d0bd85bc007dc78 c0dd45ee383a3f06d868 1dc1bb6df377def00000 d55dfdefe861fec00000 1c1df8efc0703f0703f3 1dc1f80ff871c7c71c70 c1ddc6cc3f7e1d37ec5c dd9df8edb75bf0a7fdf3 ddd5fdaff87bf7c61be3"
mins=set()
for h in H.split():
    for p in itertools.permutations(range(3)):
        mins.add(sum(1<<si[norm(tuple(x for j in p for x in t[2*j:2*j+2]))]
                     for i,t in enumerate(S) if int(h,16)>>i&1))
assert len(mins)==55 and all(any(c&m==c for c in cores) for m in mins)
allowed=[[[[int(bool(m&(1<<si[norm(a+b+c)]))) for c in D] for b in D] for a in D] for m in cores]
words={};lut=array("H")
for w in itertools.product(range(12),repeat=5):
    t=norm(tuple(c for j in w for c in D[j]))
    q=tuple(di[t[i:i+2]] for i in range(0,10,2))
    lut.append(words.setdefault(q,len(words)))
assert len(words)==10376

# Independent end-to-end pass: strengthened core at index 5, no eighth
# option, no pentagon dominance mapping, no transferred exceptions.
src=r'''
#include <bits/stdc++.h>
using namespace std;
using V=vector<int>;using U=uint16_t;using L=uint64_t;
constexpr int W=10376,N=16807,K=(W+63)/64,Q=(N+63)/64;
using Mat=array<U,12>;using Words=array<L,K>;using Pats=array<L,Q>;
int ok[7][12][12][12],rev_[12],freq[W],sz[N],stamp[W],epoch;
U lut[248832];array<int,5> w[W];Words reach[N];Pats accepts[W],unmet[W];V prior;
Mat trans(const Mat&a){Mat b{};for(int i=0;i<12;i++)for(int j=0;j<12;j++)if(a[i]&(1<<j))b[j]|=1<<i;return b;}
Mat mul(const Mat&a,const Mat&b){Mat r{};for(int i=0;i<12;i++){int t=a[i];while(t){r[i]|=b[__builtin_ctz(t)];t&=t-1;}}return r;}
bool close(const Mat&a,const Mat&b){for(int i=0;i<12;i++)if(a[i]&b[i])return true;return false;}
int word(int a,int b,int c,int d,int e){return lut[(((a*12+b)*12+c)*12+d)*12+e];}
void pentagons(){
 Mat T[7][12]{};for(int m=0;m<7;m++)for(int s=0;s<12;s++)for(int i=0;i<12;i++)for(int j=0;j<12;j++)if(ok[m][rev_[i]][j][s])T[m][s][i]|=1<<j;
 using Double=array<Mat,49>;using Triple=array<Mat,343>;
 map<array<int,2>,Double> A;map<array<int,3>,Triple>B;
 for(int h=0;h<W;h++){auto [a,b,c,d,e]=w[h];auto [i,fi]=A.try_emplace({a,b});auto [j,fj]=B.try_emplace({c,d,e});
 if(fi)for(int x=0;x<7;x++)for(int y=0;y<7;y++)i->second[7*x+y]=mul(T[x][a],T[y][b]);
 if(fj)for(int x=0;x<7;x++)for(int y=0;y<7;y++){Mat p=mul(T[x][c],T[y][d]);for(int z=0;z<7;z++)j->second[(7*x+y)*7+z]=trans(mul(p,T[z][e]));}
 int r=0;for(auto&aa:i->second)for(auto&bb:j->second){if(close(aa,bb)){reach[r][h/64]|=1ULL<<(h%64);accepts[h][r/64]|=1ULL<<(r%64);freq[h]++;sz[r]++;}r++;}}
 cout<<"pentagon patterns "<<N<<" projection min/max "<<*min_element(sz,sz+N)<<" "<<*max_element(sz,sz+N)<<endl;
}
struct Cand{U h;unsigned char l0,l1,l2;};vector<Cand> cs[W];
int leafID[7][12][12];U leaf[7][12][12];vector<vector<U>> center[7];
void claw(){
 vector<U>ms;for(int m=0;m<7;m++)for(int x=0;x<12;x++)for(int y=0;y<12;y++){U z=0;for(int s=0;s<12;s++)if(ok[m][rev_[s]][rev_[x]][rev_[y]])z|=1<<s;
 leaf[m][x][y]=z;ms.push_back(z);}
 sort(ms.begin(),ms.end());ms.erase(unique(ms.begin(),ms.end()),ms.end());
 for(int m=0;m<7;m++){for(int x=0;x<12;x++)for(int y=0;y<12;y++)leafID[m][x][y]=lower_bound(ms.begin(),ms.end(),leaf[m][x][y])-ms.begin();
 center[m].assign(ms.size(),vector<U>(ms.size()));for(int x=0;x<int(ms.size());x++)for(int y=0;y<int(ms.size());y++)for(int a=0;a<12;a++)if(ms[x]&(1<<a))for(int b=0;b<12;b++)if(ms[y]&(1<<b))for(int c=0;c<12;c++)if(ok[m][a][b][c])center[m][x][y]|=1<<c;}
 for(int h=0;h<W;h++){auto [p0,p1,p2,p3,p4]=w[h];auto&v=cs[h];v.reserve(1728);
 for(int x=0;x<12;x++)for(int y=0;y<12;y++)for(int z=0;z<12;z++){int j=word(x,z,rev_[p2],y,rev_[p4]);if(freq[j])v.push_back({U(j),(unsigned char)x,(unsigned char)y,(unsigned char)z});}
 sort(v.begin(),v.end(),[](auto a,auto b){return freq[a.h]>freq[b.h];});}
 vector<double>gain(W);for(int h=0;h<W;h++)for(int r=0;r<N;r++)if(reach[r][h/64]&(1ULL<<(h%64)))gain[h]+=1./sz[r];
 prior.resize(W);iota(prior.begin(),prior.end(),0);sort(prior.begin(),prior.end(),[&](int a,int b){return gain[a]>gain[b];});
}
// For a concrete left word, unmet[h] is the set of right pentagon
// patterns having no simultaneously compatible word. Stop only when empty.
array<int,4> m;Pats full;long long calls;
void eval(int h){if(stamp[h]==epoch)return;stamp[h]=epoch;calls++;auto&p=w[h];auto&u=unmet[h];u=full;int active[Q],n=Q;iota(active,active+Q,0);
 auto&a=leafID[m[1]][p[0]];auto&b=leafID[m[2]][p[1]];auto&c=leaf[m[3]][p[3]];auto&M=center[m[0]];
 for(auto t:cs[h]){if(!(M[a[t.l0]][b[t.l1]]&c[t.l2]))continue;auto& acc=accepts[t.h];int k=0;
 for(int j=0;j<n;j++){int z=active[j];if((u[z]&=~acc[z]))active[k++]=z;}n=k;if(!n)return;}}
struct Node{int l=-1,r=-1,p=-1;V common;};vector<Node> tree;
int build(V v){int a=tree.size();tree.emplace_back();Words mask=reach[v.front()];for(int p:v)for(int j=0;j<K;j++)mask[j]&=reach[p][j];
 for(int h:prior)if(mask[h/64]&(1ULL<<(h%64))){tree[a].common.push_back(h);if(v.size()>1&&tree[a].common.size()==40)break;}
 if(v.size()==1){tree[a].p=v[0];return a;}int split=-1,best=0,samples=0;
 for(int h:prior){if(mask[h/64]&(1ULL<<(h%64)))continue;int n=0;for(int p:v)n+=(reach[p][h/64]>>(h%64))&1;int s=min<int>(n,v.size()-n);if(s>best)best=s,split=h;if(2*s>=int(v.size())-1||(++samples==96&&best))break;}
 V l,r;if(split<0){l.assign(v.begin(),v.begin()+v.size()/2);r.assign(v.begin()+v.size()/2,v.end());}else for(int p:v)((reach[p][split/64]>>(split%64)&1)?l:r).push_back(p);
 int i=build(move(l)),j=build(move(r));tree[a].l=i;tree[a].r=j;return a;}
long long bad=0;
void visit(int i,const Pats&pending){auto&v=tree[i];Pats rem=pending;int ix[Q],n=0;for(int j=0;j<Q;j++)if(rem[j])ix[n++]=j;
 for(int h:v.common){eval(h);auto&u=unmet[h];int k=0;for(int j=0;j<n;j++){int t=ix[j];if((rem[t]&=u[t]))ix[k++]=t;}n=k;if(!n)return;}
 if(v.p<0){visit(v.l,rem);visit(v.r,rem);return;}for(int j=0;j<n;j++){int z=ix[j];L b=rem[z];while(b){int p=64*z+__builtin_ctzll(b);b&=b-1;if(bad<10)cout<<"no match: claw index "<<epoch-1<<" pentagons "<<v.p<<" "<<p<<endl;bad++;}}}
int main(){ifstream f("tables");for(auto&i:rev_)f>>i;for(auto&a:ok)for(auto&b:a)for(auto&c:b)for(auto&t:c)f>>t;ifstream wf("words");for(auto&r:w)for(int&j:r)wf>>j;ifstream lf("lookup",ios::binary);lf.read((char*)lut,sizeof(lut));if(!lf)abort();
 pentagons();claw();V v(N);iota(v.begin(),v.end(),0);build(move(v));full.fill(~0ULL);full.back()=(1ULL<<(N%64))-1;
 for(int i=0;i<2401;i++){epoch=i+1;int q=i;for(int j=3;j>=0;j--){m[j]=q%7;q/=7;}visit(0,full);if(epoch%400==0||epoch==2401)cout<<"claws "<<epoch<<" failures "<<bad<<" word responses "<<calls<<endl;}
 cout<<"total tested "<<2401LL*N*N<<" accepted "<<2401LL*N*N-bad<<endl;}
'''
with tempfile.TemporaryDirectory(dir=".") as d:
    p=Path(d);(p/"s.cpp").write_text(src)
    subprocess.run(["g++","-O3","-std=c++17","s.cpp","-o","run"],cwd=p,check=True)
    (p/"lookup").write_bytes(lut.tobytes())
    (p/"words").write_text("\n".join(" ".join(map(str,w)) for w in words))
    with (p/"tables").open("w") as f:
        print(*R,file=f)
        for a in allowed:print(*(t for b in a for c in b for t in c),file=f)
    t0=time.monotonic()
    try:subprocess.run(["./run"],cwd=p,check=True,timeout=273)
    except subprocess.TimeoutExpired:print("cross-check time cap; only reported complete prefixes count")
    print("seconds",round(time.monotonic()-t0,1))
```
