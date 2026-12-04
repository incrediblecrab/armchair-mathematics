```python
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run, Popen, PIPE
from itertools import combinations
from bisect import bisect_left
from collections import Counter, defaultdict
from math import comb, isqrt

# Each run is self-contained: the sandbox does not preserve the previous build.
source = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using U=uint64_t;
using V=vector<int>;
using A=array<U,4>;
constexpr U Q=2147483647, ONE=0x0001000100010001ULL, HI=ONE<<15;
constexpr int FB=12289;
U subq(U a,U b){return a>=b?a-b:a+Q-b;}
U iq(U a){U v=1;for(U e=Q-2;e;e>>=1,a=a*a%Q)if(e&1)v=v*a%Q;return v;}
struct Mod {
    int p;
    U red(U x)const{return x-((((x+ONE*(32768-p))&HI)>>15)*p);}
    U add(U x,U y)const{return red(x+y);}
    U sub(U x,U y)const{return red(x+ONE*p-y);}
    U col(int k,int a)const{
        U v=0;
        for(int j=0;j<4;j++){v|=U(a)<<(16*j);a=int64_t(a)*k%p;}
        return v;
    }
};
template<class F> void tuples(int t,int lo,int hi,const vector<U>&v,Mod f,bool alt,F visit){
    if(!t){visit(0,0,hi);return;}
    for(int a=lo;a<=hi-t;a++){
        if(t==1){visit(v[a],U(a),a);continue;}
        for(int b=a+1;b<=hi-t+1;b++){
            U s=alt?f.sub(v[a],v[b]):f.add(v[a],v[b]),ab=(U(a)<<10)|b;
            if(t==2){visit(s,ab,a);continue;}
            for(int c=b+1;c<hi;c++)visit(f.add(s,v[c]),(ab<<10)|c,a);
        }
    }
}
struct Entry{U key,code;int next;};
vector<U> meet(int t,const vector<U>&v,Mod f,bool alt,U target){
    static V head;
    static vector<Entry> rows;
    int K=v.size(),i=t/2,j=t-i,M=K-j,num=1;
    assert(K<=1024 && t<=6 && t<=K);
    for(int a=1;a<=i;a++)num=num*(M-a+1)/a;
    int lg=1;while((1<<lg)<num)lg++;
    head.assign(1<<lg,-1); rows.clear();rows.reserve(num);
    auto hash=[&](U x){return ((x^(x>>25)^(x>>46))*11400714819323198485ULL)>>(64-lg);};
    tuples(i,0,K-j,v,f,alt,[&](U s,U code,int){
        int h=hash(s);rows.push_back({s,code,head[h]});head[h]=int(rows.size())-1;
    });
    vector<U> out;
    tuples(j,i,K,v,f,alt,[&](U s,U code,int first){
        U key=(alt&&(i&1))?f.add(target,s):f.sub(target,s);
        for(int h=head[hash(key)];h>=0;h=rows[h].next){
            auto &e=rows[h];
            if(e.key==key && (!i||int(e.code&1023)<first))
                out.push_back((e.code<<(10*j))|code);
        }
    });
    return out;
}
struct Search{
    int N,m,cuts,d;
    bool trace;
    const V &primes;
    vector<pair<int,int>> bands;
    map<int,V> rows;
    vector<A> qc;
    // depths; prefixes with 2,1,0 holes; invertible H; admissible sum;
    // integer node sets recovered with 2,1,0 holes; full mod-Q hits.
    array<U,10> cnt{};
    Search(int n,const V &ps,bool tr):N(n),trace(tr),primes(ps),qc(N+1){
        vector<U> inv(N+1);inv[1]=1;
        for(int k=2;k<=N;k++)inv[k]=Q-(Q/k)*inv[Q%k]%Q;
        U w=1;
        for(int k=0;k<=N;k++){
            U a=w;
            for(int j=0;j<4;j++,a=a*k%Q)qc[k][j]=a;
            if(k<N)w=Q-(w*(N-k)%Q)*inv[k+1]%Q;
        }
    }
    const V& row(int p){
        auto it=rows.find(p);if(it!=rows.end())return it->second;
        int b=min(N/2,N>=p?N-p:N);
        V w(b+1,1),inv(b+2,1);
        for(int k=2;k<=b;k++)inv[k]=p-(p/k)*inv[p%k]%p;
        for(int k=0;k<b;k++)w[k+1]=p-(int64_t(w[k])*(N-k)%p)*inv[k+1]%p;
        return rows.emplace(p,move(w)).first->second;
    }
    bool neg(int rank,int k,int holes)const{
        return cuts && ((rank+(2*k>N?holes:0))&1);
    }
    void emit(char tag,int b,const V &v){
        cout<<tag<<' '<<N<<' '<<m<<' '<<cuts<<' '<<b;
        for(int k:v)cout<<' '<<k;
        cout<<'\n';
    }
    void finish(V v,int b){
        int h=m-v.size(),lo=b+1,hi=N-b-1;
        cnt[3-h]++;
        if(trace)emit('T',b,v);
        A s{};
        for(int i=0;i<int(v.size());i++)
            for(int j=0;j<4;j++)
                s[j]=neg(i,v[i],h)?(s[j]+qc[v[i]][j])%Q:subq(s[j],qc[v[i]][j]);
        if(h==2){
            U H=subq(s[0]*s[2]%Q,s[1]*s[1]%Q);
            if(!H)return;
            cnt[4]++;
            U I=iq(H),sm=subq(s[0]*s[3]%Q,s[1]*s[2]%Q)*I%Q;
            if(int64_t(sm)<2*lo+1 || int64_t(sm)>2*hi-1)return;
            cnt[5]++;
            U pr=subq(s[1]*s[3]%Q,s[2]*s[2]%Q)*I%Q;
            int64_t D=int64_t(sm*sm)-4*int64_t(pr);
            if(D<=0)return;
            int64_t z=sqrt(double(D));
            while((z+1)*(z+1)<=D)z++;
            while(z*z>D)z--;
            if(z*z!=D || ((int64_t(sm)-z)&1))return;
            int u=(int64_t(sm)-z)/2,vv=(int64_t(sm)+z)/2;
            if(u<lo||vv>hi)return;
            v.push_back(u);v.push_back(vv);
        }else if(h==1){
            if(!s[0])return;
            int u=s[1]*iq(s[0])%Q;
            if(u<lo||u>hi||s[1]*u%Q!=s[2]||s[2]*u%Q!=s[3])return;
            v.push_back(u);
        }else{
            assert(!h);
            if(s!=A{})return;
        }
        cnt[8-h]++;
        sort(v.begin(),v.end());
        A full{};
        for(int i=0;i<m;i++)for(int j=0;j<4;j++)
            full[j]=neg(i,v[i],0)?subq(full[j],qc[v[i]][j]):(full[j]+qc[v[i]][j])%Q;
        if(full==A{}){cnt[9]++;emit('F',b,v);}
    }
    void stage(int idx,const V&old){
        assert(idx<int(bands.size()));
        auto [b,p]=bands[idx];
        int lo=idx?bands[idx-1].first+1:d,oldn=old.size();
        V ks;
        for(int k=lo+(!idx);k<=b;k++)ks.push_back(k);
        for(int k=max(b+1,N-b);k<=N-lo;k++)ks.push_back(k);
        int lb=max({oldn,m-max(0,N-2*b-1),p==FB?m:(idx==0?2:idx==1?4:5)});
        int ub=min(m,oldn+int(ks.size()));
        if(lb>ub)return;
        Mod f{p};
        const auto &w=row(p);
        auto col=[&](int k){
            int a=w[min(k,N-k)];
            if(2*k>N && (N&1))a=p-a;
            return f.col(k,a);
        };
        U target=0;
        int left=0;
        for(int i=0;i<oldn;i++){
            int k=old[i];left+=(2*k<=N);
            target=neg(i,k,m-oldn)?f.add(target,col(k)):f.sub(target,col(k));
        }
        vector<U> base;
        for(int k:ks)base.push_back(col(k));
        for(int r=lb;r<=ub;r++){
            if(p!=FB && r<=4 && ((r&1)||d+p>N-d))continue;
            int t=r-oldn;
            auto v=base;
            for(int i=0;i<int(ks.size());i++)if(neg(left,ks[i],m-r))v[i]=f.sub(0,v[i]);
            for(U code:meet(t,v,f,cuts,target)){
                auto nodes=old;
                for(int j=0;j<t;j++,code>>=10)nodes.push_back(ks[code&1023]);
                sort(nodes.begin(),nodes.end());
                if(m-r<=2)finish(nodes,b);
                else stage(idx+1,nodes);
            }
        }
    }
    void test(int mm,int cc){
        m=mm;cuts=cc;cnt={};
        for(d=0;N-2*d+1>=m;d++){
            cnt[0]++;bands.clear();
            auto it=upper_bound(primes.begin(),primes.end(),N-d);
            while(it!=primes.begin()&&bands.size()<3){
                int p=*--it;if(2*p<=N)break;
                bands.emplace_back(N-p,p);
            }
            if(bands.size()<3)bands.emplace_back(N/2,FB);
            stage(0,V{d});
        }
        cout<<"C "<<N<<' '<<m<<' '<<cuts;
        for(U c:cnt)cout<<' '<<c;
        cout<<endl;
    }
};
int main(int argc,char**argv){
    int L=atoi(argv[1]),H=atoi(argv[2]),tr=atoi(argv[3]);
    V primes;
    for(int p=2;p<=H;p++){bool ok=1;for(int a:primes){if(a*a>p)break;if(p%a==0){ok=0;break;}}if(ok)primes.push_back(p);}
    for(int N=(tr?L:L-1);N<=H;N++){
        Search s(N,primes,tr);
        for(int m:{6,7})for(int c:{0,1})
            if(tr||(L<=N+c&&N+c<=H))s.test(m,c);
    }
}
'''
def signed_row(n):
    w=[1]
    for k in range(n):
        w.append(w[-1]*(k-n)//(k+1))
    return w

def certificate(N,cuts,K):
    n=N+cuts
    w=signed_row(n)
    occ=([k for k in range(n+1) if bisect_left(K,k)%2] if cuts else K)
    return tuple(sum(w[k]*(2*k-n)**j for k in occ) for j in range(4))

with TemporaryDirectory(prefix="sparse67_") as tmp:
    cc=Path(tmp)/"s.cc"
    exe=Path(tmp)/"search"
    cc.write_text(source)
    run(["c++","-std=c++17","-O3",str(cc),"-o",str(exe)],check=True)
    tested=Counter()
    got=defaultdict(set)
    found=defaultdict(set)
    for line in run([str(exe),"5","15","1"],capture_output=True,text=True,check=True).stdout.splitlines():
        tag,*z=line.split()
        N,m,c,*rest=map(int,z)
        if tag=="T":
            got[N,m,c].add((rest[0],tuple(rest[1:])))
        elif tag=="F" and certificate(N,c,rest[1:])==(0,)*4:
            found[N,m,c].add(tuple(rest[1:]))
    for N in range(5,16):
        w=signed_row(N)
        primes=[p for p in range(N,2,-1) if all(p%a for a in range(2,isqrt(p)+1))]
        for m in (6,7):
            for c in (0,1):
                wanted=set()
                exact=set()
                for K in combinations(range(N+1),m):
                    if K[0]>N-K[-1]:
                        continue
                    tested["canonical complete sets"]+=1
                    if not any(certificate(N,c,K)):
                        exact.add(K)
                    mom=[sum(w[k]*k**j*(-1)**(c*i) for i,k in enumerate(K)) for j in range(4)]
                    ps=[p for p in primes if N//2<p<=N-K[0]][:3]
                    for b,p in [(N-p,p) for p in ps]+[(N//2,12289)]:
                        if any(a%p for a in mom):
                            break
                        active=tuple(k for k in K if min(k,N-k)<=b)
                        if len(active)>=m-2:
                            wanted.add((b,active))
                            break
                assert wanted==got[N,m,c] and exact==found[N,m,c],(N,m,c,wanted^got[N,m,c],exact^found[N,m,c])
                tested["matched terminal prefixes"]+=len(wanted)
    print("small brute-force check",dict(tested),"integer controls",[(key,sorted(v)) for key,v in found.items() if v],flush=True)

    totals=defaultdict(lambda:[0]*10)
    calls=Counter()
    with Popen([str(exe),"8193","8224","0"],stdout=PIPE,text=True) as proc:
        for line in proc.stdout:
            tag,*z=line.split()
            N,m,c,*rest=map(int,z)
            if tag=="F":
                K=tuple(rest[1:])
                M=certificate(N,c,K)
                print("full modular survivor",N+c,m,c,K,"integer four zeros?",not any(M),flush=True)
                if not any(M):
                    print("COUNTEREXAMPLE n, cuts?, nodes, original centered moments:",N+c,c,K,M,flush=True)
            elif tag=="C":
                calls[m,c]+=1
                totals[m,c]=[a+b for a,b in zip(totals[m,c],rest)]
                if N in (8193,8200,8208,8216,8223) and (m,c)==(7,1):
                    print("completed through N",N,"running totals",dict(totals),flush=True)
        assert proc.wait()==0
    assert set(calls.values())=={32} and len(calls)==4
    print("counts: depths, prefixes(2/1/0 holes), nonzero H, sum in range, recovered(2/1/0 holes), full mod Q")
    for key in sorted(totals):
        print("(m,cuts)",key,"n values",calls[key],totals[key])
```
