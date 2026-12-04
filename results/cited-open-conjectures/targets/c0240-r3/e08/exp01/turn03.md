```python
import os
import shutil
import subprocess
import tempfile

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <unordered_map>
#include <vector>
using namespace std;
using M=uint32_t;
using I=int64_t;
using V=vector<uint64_t>;
using Map=unordered_map<M,I>;
constexpr M U=(1u<<31)-1;
int pc(M x){return __builtin_popcount(x);}
int ix(M x){return __builtin_ctz(x);}
M rot(M x,int k){k=(k%31+31)%31;return ((x<<k)&U)|(x>>(31-k));}
M canon(M x){
    M z=U;
    for(M y=x;y;y&=y-1) z=min(z,rot(x,-ix(y)));
    return z;
}
M lut[31][4][256];
M image(M x,int a){
    return lut[a][0][x&255]|lut[a][1][(x>>8)&255]|
           lut[a][2][(x>>16)&255]|lut[a][3][x>>24];
}
I C[32][32];
struct Triple {int a,b; M t;};
vector<Triple> triples;
vector<M> halves[2][17][31];
auto start=chrono::steady_clock::now();
double sec(){return chrono::duration<double>(chrono::steady_clock::now()-start).count();}
struct Timeout{};
void clockcheck(){if(sec()>263) throw Timeout{};}
void init(){
    C[0][0]=1;
    for(int i=1;i<=31;i++){
        C[i][0]=1;
        for(int j=1;j<=i;j++) C[i][j]=C[i-1][j]+C[i-1][j-1];
    }
    for(int a=1;a<31;a++) for(int b=0;b<4;b++) for(M z=1;z<256;z++)
        lut[a][b][z]=lut[a][b][z&(z-1)]|(1u<<(a*(8*b+ix(z))%31));
    for(int a=1;a<31;a++) for(int b=a+1;b<31;b++){
        M t=1u|(1u<<a)|(1u<<b);
        if(canon(t)==t) triples.push_back({a,b,t});
    }
    assert(triples.size()==145);
    for(int side=0;side<2;side++) for(M v=0;v<(1u<<(15+side));v++){
        M x=v<<(15*side); int s=0;
        for(M y=x;y;y&=y-1) s+=ix(y);
        halves[side][pc(x)][s%31].push_back(x);
    }
}
vector<M> reps(int d){
    vector<M> out; I centered=0;
    for(int j=max(0,d-16);j<=min(15,d);j++) for(int s=0;s<31;s++)
        for(M lo:halves[0][j][s]) for(M hi:halves[1][d-j][(31-s)%31]){
            M D=lo|hi; centered++;
            bool keep=true;
            for(int a=2;a<31 && keep;a++) keep=image(D,a)>=D;
            if(keep) out.push_back(D);
        }
    assert(centered*31==C[31][d]);
    I burn=centered;
    for(int a=2;a<31;a++){
        int o=1,v=a; while(v!=1){v=v*a%31;o++;}
        for(int e=0;e<=1;e++) if(d>=e && (d-e)%o==0)
            burn+=C[30/o][(d-e)/o];
    }
    assert(30*(I)out.size()==burn);
    sort(out.begin(),out.end());
    return out;
}
struct Local{
    M R[31],point[31]={};
    Local(M D){
        for(int i=0;i<31;i++){
            R[i]=rot(D,i);
            for(M x=R[i];x;x&=x-1) point[ix(x)]|=1u<<i;
        }
    }
    Map weights(){
        Map w={{U,1}};
        for(M x=R[0];x;x&=x-1){
            M p=point[ix(x)];
            Map next=w;
            next.reserve(2*w.size());
            for(auto [m,v]:w) if(pc(m&p)>=3) next[m&p]+=v;
            w.swap(next);
        }
        return w;
    }
};
Map anchored(const Map& local,Triple tr){
    Map w;
    w.reserve(3*local.size());
    for(auto [m,v]:local) for(int s:{0,tr.a,tr.b}){
        auto r=w.emplace(rot(m,s),v);
        assert(r.second || r.first->second==v);
    }
    return w;
}
struct Solver{
    vector<M> m;
    vector<I> w;
    vector<char> single;
    vector<V> witness;
    V adj,answer;
    int N,L;
    I best=0,nodes=0;
    uint64_t edgeword(int i,int j) const{
        if(!adj.empty()) return adj[(size_t)i*L+j];
        uint64_t z=0;
        for(M x=m[i];x;x&=x-1) z|=witness[ix(x)][j];
        return ~z;
    }
    Solver(const Map& W,M T){
        vector<pair<I,M>> a;
        for(auto [x,v]:W) a.emplace_back(v,x);
        sort(a.begin(),a.end(),[](auto p,auto q){
            if(p.first!=q.first) return p.first>q.first;
            if(pc(p.second)!=pc(q.second)) return pc(p.second)<pc(q.second);
            return p.second<q.second;
        });
        N=a.size(); L=(N+63)/64; witness.assign(31,V(L));
        for(int i=0;i<N;i++){
            auto [v,x]=a[i]; m.push_back(x); w.push_back(v);
            single.push_back(pc(x&T)==1);
            for(M y=x;y;y&=y-1) witness[ix(y)][i/64]|=1ull<<(i%64);
        }
        if((size_t)N*L<=12000000){
            adj.assign((size_t)N*L,0);
            for(int i=0;i<N;i++){
                auto row=adj.data()+(size_t)i*L;
                for(M y=m[i];y;y&=y-1){
                    auto &s=witness[ix(y)];
                    for(int j=0;j<L;j++) row[j]|=s[j];
                }
                for(int j=0;j<L;j++) row[j]=~row[j];
            }
        }
        auto seed=[&](V s){
            I v=0;
            for(int i=0;i<N;i++) if(s[i/64]>>(i%64)&1) v+=w[i];
            if(v>best){best=v;answer=s;}
        };
        for(M z=T;z;z&=z-1) seed(witness[ix(z)]);
        V doubles(L),all(L,~0ull);
        if(N%64) all.back()=(1ull<<(N%64))-1;
        I total=0;
        for(int i=0;i<N;i++){
            if(!single[i]) doubles[i/64]|=1ull<<(i%64);
            total+=w[i];
        }
        seed(doubles);
        visit(all,total);
    }
    // A group of two or three mutually disjoint full masks can contribute
    // at most one copy per weight layer. Subtract the forced omissions.
    int bound(const V& S,I ub){
        V free=S;
        vector<I> left=w;
        int pivot=-1;
        for(int b=0;b<L;b++) while(free[b]){
            int i=64*b+__builtin_ctzll(free[b]),j=-1,k=-1;
            for(int h=b;h<L;h++) if(auto z=free[h]&edgeword(i,h)){
                j=64*h+__builtin_ctzll(z);break;
            }
            if(j<0){free[b]&=~(1ull<<(i%64));continue;}
            if(pivot<0) pivot=single[i]?i:j;
            for(int h=b;h<L;h++) if(auto z=free[h]&edgeword(i,h)&edgeword(j,h)){
                k=64*h+__builtin_ctzll(z);break;
            }
            I v=min(left[i],left[j]);
            if(k>=0) v=min(v,left[k]);
            ub-=v*(1+(k>=0));
            if(ub<=best) return -2;
            for(int t:{i,j,k}) if(t>=0 && !(left[t]-=v))
                free[t/64]&=~(1ull<<(t%64));
        }
        return pivot;
    }
    void visit(const V& S,I value){
        if((++nodes&31)==0) clockcheck();
        if(value<=best) return;
        int i=bound(S,value);
        if(i==-2) return;
        if(i<0){best=value;answer=S;return;}
        assert(single[i]);
        V take=S;
        I loss=0;
        for(int b=0;b<L;b++){
            uint64_t z=S[b]&edgeword(i,b);
            take[b]^=z;
            for(;z;z&=z-1) loss+=w[64*b+__builtin_ctzll(z)];
        }
        if(loss>w[i]){
            V skip=S;
            I cut=0;
            // Any solution using a submask of m[i] can add m[i], so
            // the take branch already covers all such solutions.
            for(int b=0;b<L;b++) for(uint64_t z=S[b];z;z&=z-1){
                int j=64*b+__builtin_ctzll(z);
                if(!(m[j]&~m[i])){skip[b]^=1ull<<(j%64);cut+=w[j];}
            }
            visit(skip,value-cut);
        }
        visit(take,value-loss);
    }
    vector<M> selected(){
        vector<M> s; I v=0;
        for(int i=0;i<N;i++) if(answer[i/64]>>(i%64)&1){s.push_back(m[i]);v+=w[i];}
        assert(v==best);
        return s;
    }
};
void verify(M D,M T,Solver& sol){
    vector<M> sel=sol.selected();
    Map index; for(int i=0;i<(int)sel.size();i++) index[sel[i]]=i;
    vector<M> maximal(sel.size()); vector<I> count(sel.size());
    Local loc(D); M prior=0;
    for(M x=T;x;x&=x-1){
        int t=ix(x); M r=loc.R[t],h=r;
        for(;;){
            bool seen=false;
            for(M y=prior;y && !seen;y&=y-1) seen=!(h&~loc.R[ix(y)]);
            if(!seen){
                M mask=0;
                for(int j=0;j<31;j++) if(!(h&~loc.R[j])) mask|=1u<<j;
                auto it=index.find(mask);
                if(it!=index.end()){count[it->second]++;maximal[it->second]|=h;}
            }
            if(!h) break;
            h=(h-1)&r;
        }
        prior|=1u<<t;
    }
    I v=0;
    for(int i=0;i<(int)sel.size();i++){
        assert(count[i]>0);v+=count[i];
        M mask=0;
        for(int j=0;j<31;j++) if(!(maximal[i]&~loc.R[j])) mask|=1u<<j;
        assert(mask==sel[i]);
        for(int j=0;j<=i;j++) assert(mask&sel[j]);
    }
    assert(v==sol.best && v>(1ll<<pc(D)));
    printf("VERIFIED D=%u T=%u count=%lld selected decimal masks:",D,T,(long long)v);
    for(M m:sel) printf(" %u",m);
    puts("");exit(0);
}
int main(){
    setbuf(stdout,nullptr);init();
    {
        M D=325957321,T=131081; Local loc(D); auto E=loc.weights();
        for(auto tr:triples) if(tr.t==T){
            auto W=anchored(E,tr); I raw=0; for(auto kv:W) raw+=kv.second;
            Solver s(W,T); assert(raw==147454 && s.best==65539);
            puts("Replayed d=17 raw 147454 optimum 65539.");
        }
    }
    for(int d=23;d<=27;d++){
        auto ds=reps(d); I cap=1ll<<d;
        I closed=0,over=0,solves=0,nodes=0,rawpeak=0,optpeak=0;
        M peakD=0,peakT=0,activeD=0,activeT=0;
        int done=0,exact=0;
        try{
            for(M D:ds){
                activeD=D;activeT=0;clockcheck();
                Local loc(D);
                int hp[32]={},hc[32]={},pl[16]={};
                array<int,145> c; array<bool,145> ok;
                for(int j=1;j<31;j++) hp[pc(D&loc.R[j])]++;
                int closedD=0;
                for(int j=0;j<145;j++){
                    auto [a,b,T]=triples[j]; M core=D&loc.R[a]&loc.R[b],m=U;
                    for(M y=core;y;y&=y-1) m&=loc.point[ix(y)];
                    ok[j]=m==T;closedD+=ok[j]; c[j]=pc(core);hc[c[j]]++;
                    for(int k:{a,b,b-a}){int f=min(k,31-k);pl[f]=max(pl[f],c[j]);}
                }
                I Aup=0;
                for(int j=0;j<=d;j++){
                    I pairs=0,tris=0;
                    for(int k=j;k<=d;k++){pairs+=hp[k]*C[k][j];tris+=hc[k]*C[k][j];}
                    Aup+=min(C[d][j],min(pairs/2,3*tris));
                }
                auto lower=[&](int k){return 1ll<<pl[min(k,31-k)];};
                vector<int> candidates;
                for(int j=0;j<145;j++) if(ok[j]){
                    auto [a,b,T]=triples[j];
                    if(3*Aup-lower(a)-lower(b)-lower(b-a)+(1ll<<c[j])>cap)
                        candidates.push_back(j);
                }
                if(!candidates.empty()){
                    exact++; auto E=loc.weights(); I A=0,P[31]={};
                    for(auto [m,v]:E){
                        A+=v;
                        for(M x=m;x;x&=x-1) P[ix(x)]+=v;
                    }
                    vector<int> stab;
                    for(int a=1;a<31;a++) if(image(D,a)==D) stab.push_back(a);
                    unordered_map<M,I> cache;
                    for(int j:candidates){
                        auto tr=triples[j]; auto [a,b,T]=tr;
                        I raw=3*A-P[a]-P[b]-P[b-a]+(1ll<<c[j]);
                        if(raw<=cap) continue;
                        activeT=T;clockcheck();rawpeak=max(rawpeak,raw);
                        M key=T;for(int u:stab) key=min(key,canon(image(T,u)));
                        I opt;
                        if(cache.count(key)) opt=cache.at(key);
                        else{
                            auto W=anchored(E,tr); I check=0;
                            for(auto kv:W) check+=kv.second;
                            assert(check==raw && W.count(T));
                            Solver sol(W,T);opt=sol.best;nodes+=sol.nodes;solves++;
                            if(opt>cap) verify(D,T,sol);
                            cache[key]=opt;
                        }
                        over++;
                        if(opt>optpeak){optpeak=opt;peakD=D;peakT=T;}
                    }
                }
                closed+=closedD;done++;
            }
        }catch(Timeout&){
            printf("PARTIAL d=%d finished_D=%d/%zu closed_in_finished=%lld active D=%u T=%u optimized_or_equivalent=%lld distinct_solves=%lld max_opt=%lld at D=%u T=%u\n",
                d,done,ds.size(),(long long)closed,activeD,activeT,(long long)over,
                (long long)solves,(long long)optpeak,peakD,peakT);
            break;
        }
        printf("COMPLETE d=%d reps=%zu closed=%lld exact_local_D=%d raw_over=%lld distinct_solves=%lld nodes=%lld peak_raw=%lld peak_opt_on_survivors=%lld D=%u T=%u cap=%lld time=%.2f\n",
               d,ds.size(),(long long)closed,exact,(long long)over,(long long)solves,
               (long long)nodes,(long long)rawpeak,(long long)optpeak,peakD,peakT,(long long)cap,sec());
    }
}
'''
cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
if cc is None:
    print("Native compiler unavailable; use a NumPy-only solver on the next turn.")
else:
    with tempfile.TemporaryDirectory() as td:
        exe = os.path.join(td, "anchors")
        subprocess.run([cc, "-O3", "-march=native", "-std=c++17", "-x", "c++",
                        "-", "-o", exe], input=src, text=True, check=True)
        subprocess.run([exe], check=True)
```
