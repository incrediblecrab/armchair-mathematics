```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <numeric>
#include <sstream>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;

using I = array<int,16>;
using P = array<int,8>;
using ll = long long;
int bit(int i){return 1<<i;}
int pc(int m){return __builtin_popcount((unsigned)m);}
int lo(int m){return __builtin_ctz((unsigned)m);}
struct Side {
    I mate;
    vector<int> join;
    vector<P> act;
    int orbit;
};

vector<Side> sides(int l,int k){
    vector<Side> out;
    vector<I> D;
    for(int s : {-1,1}) for(int r=0;r<l;r++){
        I g{};
        for(int i=0;i<l;i++) g[i]=(r+s*i+l)%l;
        D.push_back(g);
    }
    for(int J=1;J<bit(l);J++) if(pc(J)==k){
        vector<I> stab;
        bool minimal=true;
        for(auto &g:D){
            int T=0;
            for(int t=J;t;t&=t-1) T|=bit(g[lo(t)]);
            if(T<J){minimal=false;break;}
            if(T==J) stab.push_back(g);
        }
        if(!minimal) continue;
        I m{},idx{};
        m.fill(-1);
        vector<int> js;
        for(int t=J;t;t&=t-1){
            int i=lo(t); m[i]=-2; idx[i]=js.size(); js.push_back(i);
        }
        auto gen=[&](auto &&self,int U)->void{
            if(U){
                int i=lo(U); U^=bit(i);
                self(self,U);
                int V=U&~(bit((i+1)%l)|bit((i+l-1)%l));
                for(;V;V&=V-1){
                    int j=lo(V); m[i]=j;m[j]=i;
                    self(self,U^bit(j));
                    m[i]=m[j]=-1;
                }
                return;
            }
            vector<P> acts;
            for(auto &g:stab){
                I z=m;
                for(int i=0;i<l;i++) z[g[i]]=m[i]<0?m[i]:g[m[i]];
                if(z<m) return;
                if(z==m){
                    P p{};
                    for(int i=0;i<k;i++) p[i]=idx[g[js[i]]];
                    acts.push_back(p);
                }
            }
            assert(!acts.empty() && 2*l%acts.size()==0);
            int orbit=2*l/acts.size();
            sort(acts.begin(),acts.end());
            acts.erase(unique(acts.begin(),acts.end()),acts.end());
            out.push_back({m,js,acts,orbit});
        };
        gen(gen,(bit(l)-1)^J);
    }
    return out;
}

struct Local {
    int a,b,n,A,B,V;
    I next{},inc{},sm{},mate{},H{};
    Local(int a_,int b_):a(a_),b(b_),n(a+b),A(bit(a)-1),B((bit(b)-1)<<a),V(A|B){
        for(int i=0;i<n;i++){
            int base=i<a?0:a, len=i<a?a:b;
            next[i]=base+(i-base+1)%len;
            inc[i]=bit(i)|bit(base+(i-base+len-1)%len);
        }
        for(int d=0;d<n;d++){
            int v=d,O=0;
            for(int j=0;j<(d<a?a:b)/2;j++){
                v=next[v]; O|=bit(v); v=next[v];
            }
            sm[d]=(d<a?A:B)^O;
        }
    }
    void build(const Side &s,const Side &t,const P &p){
        for(int i=0;i<a;i++) mate[i]=s.mate[i];
        for(int i=0;i<b;i++) mate[a+i]=t.mate[i]<0?t.mate[i]:a+t.mate[i];
        for(int i=0;i<(int)s.join.size();i++){
            int x=s.join[i],y=a+t.join[p[i]];
            mate[x]=y; mate[y]=x;
        }
        I near{};
        for(int i=0;i<n;i++){
            int j=next[i];
            near[i]|=bit(i)|bit(j); near[j]|=bit(i);
            if(mate[i]>=0){
                assert(mate[mate[i]]==i && mate[i]!=j && next[mate[i]]!=i);
                near[i]|=bit(mate[i]);
            } else assert(mate[i]==-1);
        }
        // Two distinct edges conflict strongly iff endpoints coincide or are adjacent.
        for(int i=0;i<n;i++){
            int T=0;
            for(int u=near[i]|near[next[i]];u;u&=u-1) T|=inc[lo(u)];
            H[i]=T&~bit(i);
        }
    }
    int core(int T) const{
        for(;;){
            int Q=T;
            for(int u=T;u;u&=u-1) if(pc(H[lo(u)]&Q)<4) Q^=u&-u;
            if(Q==T)return Q;
            T=Q;
        }
    }
    bool four(int S,string &word) const{
        array<int,4> classes{};
        auto go=[&](auto &&self,int T,int used)->bool{
            if(!T)return true;
            int best=-1,v=-1,avail=0;
            for(int z=T;z;z&=z-1){
                int i=lo(z),f=0;
                for(int c=0;c<used;c++) if(H[i]&classes[c]) f|=bit(c);
                if(f==15)return false;
                int score=16*pc(f)+pc(H[i]&T);
                if(score>best){best=score;v=i;avail=~f&(bit(min(4,used+1))-1);}
            }
            for(int z=avail;z;z&=z-1){
                int c=lo(z); classes[c]^=bit(v);
                if(self(self,T^bit(v),max(used,c+1)))return true;
                classes[c]^=bit(v);
            }
            return false;
        };
        if(!go(go,S,0))return false;
        word.assign(n,'1');
        for(int c=0;c<4;c++)
            for(int z=classes[c];z;z&=z-1)word[lo(z)]='2'+c;
        for(int i=0;i<n;i++){
            int j=next[i];
            assert(word[i]!=word[j]);
            if(mate[j]<0)assert(word[i]=='1'||word[j]=='1');
            if(word[i]!='1')for(int z=H[i];z;z&=z-1)assert(word[i]!=word[lo(z)]);
        }
        return true;
    }
    bool flex(string &w) const{
        int future=0;
        for(int i=0;i<n;i++)if(mate[i]<0)future|=bit(i);
        auto go=[&](auto &&self,int i,int covered,int O)->bool{
            if(i==n)return !(future&~covered) && four(V^O,w);
            int end=bit(i)|bit(next[i]);
            if(!(end&covered) && self(self,i+1,covered|end,O|bit(i)))return true;
            return self(self,i+1,covered,O);
        };
        return go(go,0,0,0);
    }
    string describe() const{
        ostringstream s;
        s<<"M=";
        for(int i=0;i<n;i++)if(mate[i]>i)s<<i<<":"<<mate[i]<<",";
        s<<" future=";
        for(int i=0;i<n;i++)if(mate[i]<0)s<<i<<",";
        return s.str();
    }
};

struct Stats {
    ll profiles=0,labelled=0,single=0,singlelabel=0,choices=0,core=0,bad=0,mixed=0,miss=0,flexmiss=0;
    int maxdegree=0;
    string firstbad,firstrescue,firstfail,firstcore;
};

int pack(const P &p,int k){
    int v=0;
    for(int i=0;i<k;i++)v=(v<<3)|p[i];
    return v;
}

void run(int a,int b){
    Local h(a,b);
    Stats z;
    for(int k=1;k<=a;k++){
        vector<Side> left=sides(a,k), other;
        if(a!=b)other=sides(b,k);
        const auto &right=a==b?left:other;
        P p{};
        iota(p.begin(),p.begin()+k,0);
        vector<P> perm;
        unordered_map<int,int> id;
        do{
            id[pack(p,k)]=perm.size();perm.push_back(p);
        }while(next_permutation(p.begin(),p.begin()+k));
        for(size_t u=0;u<left.size();u++)for(size_t v=(a==b?u:0);v<right.size();v++){
            auto &s=left[u];auto &t=right[v];
            vector<char> seen(perm.size());
            for(int q=0;q<(int)perm.size();q++)if(!seen[q]){
                auto &f=perm[q];int orbit=0;
                auto mark=[&](const P &g){
                    int x=id.at(pack(g,k));
                    if(!seen[x]){seen[x]=1;orbit++;}
                };
                for(auto &x:s.act)for(auto &y:t.act){
                    P g{};
                    for(int i=0;i<k;i++)g[x[i]]=y[f[i]];
                    mark(g);
                    if(a==b && u==v){
                        P inv{};
                        for(int i=0;i<k;i++)inv[g[i]]=i;
                        mark(inv);
                    }
                }
                assert(seen[q] && orbit);
                ll weight=ll(orbit)*s.orbit*t.orbit*(a==b && u!=v?2:1);
                h.build(s,t,f);
                string w;
                if(k==1){
                    z.single++;z.singlelabel+=weight;
                    int d=s.join[0], e=h.mate[d], S=h.sm[d]|h.sm[e];
                    for(int i=0;i<h.n;i++)if(S&bit(i)){
                        int U=i<a?h.A:h.B, defect=i<a?d:e;
                        assert(pc(h.H[i]&S&U)<=4-!!(h.inc[defect]&bit(i)));
                    }
                    assert(h.four(S,w));
                    continue;
                }
                z.profiles++;z.labelled+=weight;
                int good=0,bad=0;
                for(int d:s.join)for(int r:s.join)if(d!=r){
                    int e=h.mate[r],S=h.sm[d]|h.sm[e];
                    z.choices++;
                    for(int side=0;side<2;side++){
                        int U=side?h.B:h.A,defect=side?e:d, opposite=side?h.mate[d]:r;
                        int X=S&h.inc[opposite];
                        assert(pc(X)==1 && pc(h.H[lo(X)]&S&~U)<=3);
                        int Q=S&U;
                        for(int y=Q;y;y&=y-1){
                            int i=lo(y),j=(y&(y-1))?lo(y&(y-1)):lo(Q);
                            assert(h.H[i]&bit(j));
                            int deg=pc(h.H[i]&S);
                            assert(deg<=4+!!(X&bit(i)));
                            assert(pc(h.H[i]&Q)<=4-!!(h.inc[defect]&bit(i)));
                            z.maxdegree=max(z.maxdegree,deg);
                        }
                    }
                    int C=h.core(S);
                    assert(C==0 || C==S);
                    if(C){
                        z.core++;
                        for(int y=S;y;y&=y-1)assert(!h.core(S^(y&-y)));
                    }
                    if(h.four(S,w)){
                        good++;
                        if(C && z.firstcore.empty())
                            z.firstcore=h.describe()+" defects="+to_string(d)+","+to_string(e)+" word="+w;
                    }else{
                        assert(C);bad++;z.bad++;
                        if(z.firstbad.empty())
                            z.firstbad=h.describe()+" defects="+to_string(d)+","+to_string(e);
                    }
                }
                if(good && bad)z.mixed++;
                if(!good){
                    z.miss++;
                    if(h.flex(w)){
                        if(z.firstrescue.empty())z.firstrescue=h.describe()+" word="+w;
                    }else{
                        z.flexmiss++;
                        if(z.firstfail.empty())z.firstfail=h.describe();
                    }
                }
            }
        }
    }
    // Independent labelled matching count, without using any group action.
    vector<array<ll,3>> dp(bit(h.n));
    dp[0][0]=1;
    for(int U=1;U<=h.V;U++){
        int i=lo(U),T=U^bit(i);
        dp[U]=dp[T];
        for(int y=T;y;y&=y-1){
            int j=lo(y);
            if(h.next[i]==j || h.next[j]==i)continue;
            for(int k=0;k<3;k++)dp[U][min(2,k+(i<a && j>=a))]+=dp[T^bit(j)][k];
        }
    }
    assert(dp.back()[1]==z.singlelabel && dp.back()[2]==z.labelled);
    cout<<a<<","<<b<<" single="<<z.single<<" singleLabel="<<z.singlelabel
        <<" multi="<<z.profiles<<" multiLabel="<<z.labelled<<" choices="<<z.choices
        <<" fullCore="<<z.core<<" maxDeg="<<z.maxdegree<<" badChoices="<<z.bad
        <<" mixed="<<z.mixed<<" fixedMiss="<<z.miss<<" flexMiss="<<z.flexmiss<<endl;
    if(!z.firstcore.empty())cout<<"  colorable full core: "<<z.firstcore<<endl;
    if(!z.firstbad.empty())cout<<"  bad choice: "<<z.firstbad<<endl;
    if(!z.firstrescue.empty())cout<<"  flex rescue: "<<z.firstrescue<<endl;
    if(!z.firstfail.empty())cout<<"  FLEX FAILURE: "<<z.firstfail<<endl;
}
int main(){
    for(int n=6;n<=16;n+=2)
        for(int a=3;2*a<=n;a+=2)run(a,n-a);
}
'''
with TemporaryDirectory() as td:
    path = Path(td)
    (path/"pairs.cpp").write_text(src)
    subprocess.run(["c++","-O2","-std=c++17",str(path/"pairs.cpp"),"-o",str(path/"pairs")],check=True)
    subprocess.run([str(path/"pairs")],check=True,timeout=275)
```
