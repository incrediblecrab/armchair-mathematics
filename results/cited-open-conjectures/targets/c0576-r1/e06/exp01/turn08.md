```python
# Height six, b_B=6, every other b independently 0 or 1. Unlike the
# preceding relaxation, propagate required binary lines into *every* plane
# of their pencils, before testing the simultaneous interval allocations.
import itertools, math, pathlib, tempfile, subprocess
P=[1<<i for i in range(8)]
L=[sum(z) for z in itertools.combinations(P,2)]
pairs=[P[i]|P[i+4] for i in range(4)]
sub=lambda a,b:a&b==a
X=pairs[0]|pairs[2]
Q=[s|t for s,t in itertools.combinations(pairs,2) if s|t!=X]
H=sorted(Q+[sum(z) for z in itertools.combinations(P,3) if not any(sub(sum(z),q) for q in Q)])
aut=[]
for pi in itertools.permutations(range(4)):
    if {pi[0],pi[2]}!={0,2}:continue
    for f in itertools.product(range(2),repeat=4):
        img=[1<<(pi[i%4]+4*(i//4^f[i%4])) for i in range(8)]
        aut.append([sum(img[i] for i in range(8) if a>>i&1) for a in range(256)])
Bs=sorted({min(g[l] for g in aut) for l in L})
def prefixes(t,v,p,ss=()):
    if p<=0:
        yield ss
    elif t>=3 and (t**3-6)*p<=v*math.comb(t,3):
        if v>=t**3-6:
            yield from prefixes(t,v-t**3+6,p-math.comb(t,3),ss+(t,))
        yield from prefixes(t-1,v,p,ss)
seqs=list(prefixes(6,863,71))
# A low plane of height <=2 can pay one cube unit per positive binary
# line it contains. The remaining bonus is <=(number of high incidences-1)_+
# per eligible line. Thus each additional high plane improves the bonus by
# at most six, which justifies these prefixes even with unassigned heights.
print("prefixes:",seqs,flush=True)
src=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <vector>
using namespace std;
struct Edge{int mask,h;};
int H[41],L[28],B,ib,orb[41],fixedh[41],elig[28],pcount[28],psum[28];
vector<int> ins[41],pen[28],off,seq;
vector<vector<int>> packages[41];
long long nodes,screened,propfail,lpbad,vbad,surv,exacthits;
bool timeout_;
auto deadline_=chrono::steady_clock::now(),global_=deadline_;
int C2(int j){return j*(j-1)/2;}
int C3(int j){return j*(j-1)*(j-2)/6;}
int cube(int j){return j*j*j;}

// 1 = integer-verified dual obstruction, 0 = integer-verified scaled cover,
// 2 = unknown. Identical supports are merged by taking their largest demand.
int cover(const vector<Edge>& raw,int budget){
    if(budget<0)return 1;
    int dem[256]={};for(auto x:raw)dem[x.mask]=max(dem[x.mask],x.h);
    if(dem[0])return 1;
    vector<Edge> v;for(int s=1;s<256;++s)if(dem[s])v.push_back({s,dem[s]});
    int m=v.size(),n=m+8,bas[8];if(!m)return 0;
    double a[9][84]={};if(n>=84)return 2;
    for(int e=0;e<8;++e){
        for(int i=0;i<m;++i)a[e][i]=(v[i].mask>>e)&1;
        a[e][bas[e]=m+e]=1;a[e][n]=1;
    }
    for(int i=0;i<m;++i)a[8][i]=-v[i].h;
    for(int step=0;step<160;++step){
        int j=-1,r=-1;
        for(int t=0;t<n;++t)if(a[8][t]<-1e-8){j=t;break;}
        if(j==-1)break;
        for(int e=0;e<8;++e)if(a[e][j]>1e-8){
            double q=a[e][n]/a[e][j];
            if(r<0||q<a[r][n]/a[r][j]-1e-8||
               (fabs(q-a[r][n]/a[r][j])<1e-8&&bas[e]<bas[r]))r=e;
        }
        if(r<0)return 2;
        double d=a[r][j];for(int t=0;t<=n;++t)a[r][t]/=d;
        for(int e=0;e<9;++e)if(e!=r){
            double f=a[e][j];if(fabs(f)<1e-13)continue;
            for(int t=0;t<=n;++t)a[e][t]-=f*a[r][t];
        }
        bas[r]=j;
    }
    if(a[8][n]>budget+1e-8){
        long long val=0,load[8]={};
        for(int e=0;e<8;++e)if(bas[e]<m){
            if(!(fabs(a[e][n])<2))return 2;
            auto edge=v[bas[e]];
            long long z=max(0LL,llround(100000*a[e][n]));
            val+=z*edge.h;
            for(int k=0;k<8;++k)if(edge.mask>>k&1)load[k]+=z;
        }
        if(val>budget*(*max_element(load,load+8)))return 1;
    }
    for(int den:{1,2,3,4,5,6,7,8,9,10,12,24,60,420,2520}){
        int w[8]={},sum=0;bool ok=true;
        for(int e=0;e<8;++e){
            if(!(fabs(a[8][m+e])<1000))return 2;
            sum+=(w[e]=max(0,(int)llround(den*a[8][m+e])));
        }
        if(sum>budget*den)continue;
        for(auto edge:v){
            int s=0;for(int e=0;e<8;++e)if(edge.mask>>e&1)s+=w[e];
            if(s<edge.h*den){ok=false;break;}
        }
        if(ok)return 0;
    }
    return 2;
}
void leaf(int Vbase){
    ++screened;
    int b[28]={},h[41];b[ib]=6;copy(fixedh,fixedh+41,h);
    bool changed=true;
    while(changed){
        changed=false;
        for(int l=0;l<28;++l)if(l!=ib){
            int sum=0;for(int j:pen[l])sum+=h[j];
            if(sum>12){
                if(!elig[l]){++propfail;return;}
                if(!b[l]){b[l]=1;changed=true;}
            }
            if(b[l]){
                int cost=0;for(int j:pen[l])cost+=max(0,h[j]-1);
                if(cost>11){++propfail;return;}
            }
        }
        for(int j=0;j<41;++j){
            int t=h[j];
            for(auto &pack:packages[j]){
                int n=0;for(int l:pack)n+=b[l];t=max(t,n);
            }
            if(t>6||(fixedh[j]&&t>fixedh[j])){++propfail;return;}
            if(t>h[j]){h[j]=t;changed=true;}
        }
    }
    // Charge omitted planes c_H per incident positive binary line. The
    // leftover cube is nonnegative, even at c_H=1,2. A forced binary line
    // contributes at most A_l-12 after charging (exactly A_l-12-2 delta).
    int upper=Vbase;
    for(int l=0;l<28;++l)if(elig[l])
        upper+=b[l]?psum[l]-12:max(0,psum[l]-12);
    for(int j:off)if(!fixedh[j]&&h[j]){
        int cap=0;for(int l:ins[j])cap+=elig[l];
        int loss=10000;
        for(int t=h[j];t<=6;++t){
            int n=(t==1)?1:(__builtin_popcount((unsigned)H[j])*t/2);
            loss=min(loss,cube(t)-t*min(n,cap));
        }
        upper-=loss;
    }
    if(upper<1){++vbad;return;}
    bool unknown=false;
    for(int e=0;e<8;++e){
        int p=1<<e,w[8]={},cash=12;vector<Edge> v;
        for(int l=0;l<28;++l)if((L[l]&p)&&b[l]){
            int k=__builtin_ctz((unsigned)(L[l]^p));w[k]=b[l];cash-=b[l];
        }
        for(int j=0;j<41;++j)if((H[j]&p)&&h[j]){
            int t=h[j];for(int k=0;k<8;++k)if(H[j]>>k&1)t-=w[k];
            if(t>0)v.push_back({H[j]^p,t});
        }
        int st=cover(v,cash);if(st==1){++lpbad;return;}unknown|=(st==2);
    }
    vector<Edge> v;
    for(int l=0;l<28;++l)if(b[l])v.push_back({L[l],b[l]});
    for(int j=0;j<41;++j)if(h[j])v.push_back({H[j],h[j]});
    int st=cover(v,12);if(st==1){++lpbad;return;}unknown|=(st==2);
    // For [empty,H] the budget h[j] might still increase off prefix.
    // Thus an obstruction there precludes the minimal vector, not all lifts.
    bool minimalgood=!unknown;
    for(int j=0;j<41;++j)if(h[j]){
        v.clear();for(int l:ins[j])if(b[l])v.push_back({L[l],b[l]});
        if(cover(v,h[j])!=0)minimalgood=false;
    }
    int V=1728,P=165;
    for(int j=0;j<41;++j){V-=cube(h[j]);P-=C3(h[j]);}
    for(int l=0;l<28;++l){
        int k=pen[l].size(),d=12+(k-1)*b[l];
        for(int j:pen[l])d-=h[j];
        if(d<0)minimalgood=false;
        V+=(k-1)*cube(b[l])-3*d*b[l]*b[l];
        P+=(1-d)*C2(b[l])+(k-1)*C3(b[l]);
    }
    ++surv;
    bool candidate=minimalgood&&V>0&&P<0;
    if(candidate)++exacthits;
    if(surv==1||candidate){
        printf("%s Bmask=%d U=%d minimal(V,P)=(%d,%d) lines",candidate?"VERIFY INDEPENDENTLY":"OPEN LEAF",B,upper,V,P);
        for(int l=0;l<28;++l)if(b[l])printf(" %d:%d",L[l],b[l]);
        printf(" planes");for(int j=0;j<41;++j)if(h[j])printf(" %d:%d",H[j],h[j]);
        puts("");fflush(stdout);
    }
}
void dfs(int depth,int from,int V){
    ++nodes;
    if((nodes&4095)==0&&chrono::steady_clock::now()>deadline_){timeout_=true;return;}
    int opt=V;for(int l=0;l<28;++l)if(elig[l])opt+=max(0,pcount[l]-1);
    for(int i=depth;i<(int)seq.size();++i)opt-=cube(seq[i])-6;
    if(opt<=0){++vbad;return;}
    if(depth==(int)seq.size()){leaf(V);return;}
    int t=seq[depth];
    for(int ix=from;ix<(int)off.size();++ix){
        if(timeout_||exacthits)return;
        int j=off[ix];if(fixedh[j]||(!depth&&orb[j]!=H[j]))continue;
        bool ok=true;
        for(int l:ins[j])if(psum[l]+t-(pcount[l]+1)*elig[l]>12-elig[l]){ok=false;break;}
        if(!ok)continue;
        fixedh[j]=t;
        for(int l:ins[j]){psum[l]+=t;++pcount[l];}
        dfs(depth+1,depth+1<(int)seq.size()&&seq[depth+1]==t?ix+1:0,V-cube(t));
        for(int l:ins[j]){psum[l]-=t;--pcount[l];}
        fixedh[j]=0;
    }
}
int main(){
    for(int &h:H)if(scanf("%d",&h)!=1)return 2;
    for(int &l:L)if(scanf("%d",&l)!=1)return 2;
    for(int j=0;j<41;++j){
        for(int l=0;l<28;++l)if((L[l]&H[j])==L[l]){ins[j].push_back(l);pen[l].push_back(j);}
        for(int p=1;p<256;p*=2)if(p&H[j]){
            vector<int> s;for(int l:ins[j])if(p&L[l])s.push_back(l);packages[j].push_back(s);
        }
        for(int l:ins[j])for(int f:ins[j])if(l<f&&!(L[l]&L[f]))packages[j].push_back({l,f});
    }
    int n;if(scanf("%d",&n)!=1)return 2;vector<vector<int>> all(n);
    for(auto &s:all){int k;if(scanf("%d",&k)!=1)return 2;s.resize(k);
        for(int &v:s)if(scanf("%d",&v)!=1)return 2;}
    global_=chrono::steady_clock::now()+chrono::seconds(254);
    while(scanf("%d",&B)==1){
        for(int &o:orb)if(scanf("%d",&o)!=1)return 2;
        ib=find(L,L+28,B)-L;off.clear();
        fill(psum,psum+28,0);fill(pcount,pcount+28,0);fill(elig,elig+28,1);
        for(int j=0;j<41;++j){
            fixedh[j]=((H[j]&B)==B)?6:0;
            if(!fixedh[j])off.push_back(j);else for(int l:ins[j]){psum[l]+=6;++pcount[l];elig[l]=0;}
        }
        nodes=screened=propfail=lpbad=vbad=surv=exacthits=0;timeout_=false;
        deadline_=min(global_,chrono::steady_clock::now()+chrono::seconds(49));
        for(auto &s:all){seq=s;dfs(0,0,864);if(timeout_||exacthits)break;}
        printf("Bmask=%d nodes=%lld leaves_tested=%lld forced_height_conflicts=%lld interval_obstructions=%lld volume_cuts=%lld surviving_prefixes=%lld %s\n",
               B,nodes,screened,propfail,lpbad,vbad,surv,
               exacthits?"CANDIDATE":timeout_?"NOT EXHAUSTED":surv?"NOT EXCLUDED":"EXACTLY EXCLUDED");
        fflush(stdout);
    }
}
'''
data=[*H,*L,len(seqs)]
for s in seqs:data.extend([len(s),*s])
for B in sorted(Bs,key=lambda b:-len([h for h in H if sub(b,h)])):
    gr=[g for g in aut if g[B]==B]
    data.extend([B,*(min(g[h] for g in gr) for h in H)])
with tempfile.TemporaryDirectory() as d:
    p=pathlib.Path(d)
    (p/"s.cpp").write_text(src)
    subprocess.run(["g++","-std=c++17","-O3",str(p/"s.cpp"),"-o",str(p/"s")],check=True)
    subprocess.run([str(p/"s")],input=" ".join(map(str,data)),text=True,timeout=266,check=True)
```
