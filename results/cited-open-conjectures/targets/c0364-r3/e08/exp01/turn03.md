```python
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil
import subprocess

# Each run is fresh. Regenerate the triples and certify their dimensions in
# the same process. No compiler libraries other than the C++ standard library.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;
using I=int64_t;
using Row=vector<I>;
struct Large {};
const I LIM=10000000;
void reduce_row(Row& x) {
    I m=0; for(I t:x)m=max(m,I(llabs(t)));
    if(m<32)return;
    I g=0;for(I t:x)g=gcd(g,t);
    if(g>1)for(I& t:x)t/=g;
    if(m/g>LIM)throw Large{};
}
// In a system of nonnegative forms, replace coordinate j by the form a.
// Each updated form is multiplied only by a strictly positive rational.
void subst(Row& x,const Row& a,int j) {
    I b=x[j]; if(!b)return;
    I p=a[j],g=gcd(I(llabs(p)),I(llabs(b)));
    I q=llabs(p)/g,t=(p>0?b:-b)/g;
    for(int h=0;h<(int)x.size();h++)x[h]=q*x[h]-t*a[h];
    x[j]=t;
    reduce_row(x);
}
int maxpiv=0, lpcount=0;
int cone(vector<Row> A,int D) {
    // Change to independent tight-slack coordinates. Full rank and a
    // trivial pinned cone together certify that the base centroid is relint.
    for(int j=0;j<D;j++){
        int pick=-1,best=100000;
        for(int i=0;i<(int)A.size();i++)if(A[i][j]){
            int w=(llabs(A[i][j])!=1)*500;
            for(I t:A[i])w+=(t!=0);
            if(w<best){best=w;pick=i;if(w==1)break;}
        }
        if(pick<0)return -1;
        swap(A[pick],A.back());Row a=move(A.back());A.pop_back();
        for(auto& x:A)subst(x,a,j);
    }
    // All coordinates are now nonnegative. A nonpositive form forces
    // every coordinate on its negative support to vanish.
    vector<char> live(D,1);
    bool changed=true;
    while(changed){
        changed=false;
        for(auto& x:A){
            bool pos=false;
            for(int j=0;j<D;j++)if(live[j]&&x[j]>0){pos=true;break;}
            if(!pos)for(int j=0;j<D;j++)if(live[j]&&x[j]<0){
                live[j]=0;changed=true;
            }
        }
    }
    int d=count(live.begin(),live.end(),1);
    if(!d)return 0;
    vector<Row> B;
    for(auto& x:A){
        Row b;for(int j=0;j<D;j++)if(live[j])b.push_back(x[j]);
        if(*min_element(b.begin(),b.end())<0)B.push_back(move(b));
    }
    // Maximize the sum of all remaining coordinates and basic slacks.
    // Origin is a feasible dictionary. All leaving ratios are zero, so
    // the smallest admissible basic ID implements Bland's rule exactly.
    ++lpcount;
    Row f(d,1);
    for(auto& x:B)for(int j=0;j<d;j++)f[j]+=x[j];
    reduce_row(f);
    vector<int> nb(d),ba(B.size());
    iota(nb.begin(),nb.end(),0);iota(ba.begin(),ba.end(),d);
    for(int it=0;it<20000;it++){
        maxpiv=max(maxpiv,it);
        int j=-1,r=-1;
        for(int h=0;h<d;h++)if(f[h]>0&&(j<0||nb[h]<nb[j]))j=h;
        if(j<0)return 0;
        for(int i=0;i<(int)B.size();i++)
            if(B[i][j]<0&&(r<0||ba[i]<ba[r]))r=i;
        if(r<0)return -3;
        Row a=B[r];
        for(int i=0;i<(int)B.size();i++)if(i!=r)subst(B[i],a,j);
        subst(f,a,j);
        // a[j]<0: old nonbasic x_j >= 0 becomes
        // sum_{h!=j} a[h] x_h - new_x_j >= 0.
        B[r][j]=-1;
        swap(ba[r],nb[j]);
    }
    return -4;
}

struct Hit{int n=0;array<U,3> t{};};
struct Group{string mu;array<U,3> t;int k=0,code=9,hull=0;};
map<string,vector<Group>> shapes;
map<string,int> certs;
map<array<int,3>,array<long long,2>> totals;
int shown=0;long long ns=0,ng=0;
vector<Group> build(const string& s){
    vector<int> row,right,above;
    array<int,7> last;last.fill(-1);
    for(int r=0;r<(int)s.size()/2;r++){
        int a=s[2*r]-'0',v=s[2*r+1]-'0',prev=-1;
        for(int j=v;j>a;j--){
            int k=row.size();row.push_back(r);right.push_back(prev);
            above.push_back(last[j]);last[j]=k;prev=k;
        }
    }
    int used[16]{},word[16]{},m=row.size();assert(m<=13);
    map<U,Hit> h;
    auto dfs=[&](auto&& self,int k,U c,U t)->void{
        if(k==m){
            auto& z=h[c];if(z.n<3)z.t[z.n]=t;
            if(z.n<4)++z.n;return;
        }
        int lo=above[k]<0?1:1+word[above[k]],hi=right[k]<0?row[k]+1:word[right[k]];
        for(int j=lo;j<=hi;j++)if(j==1||used[j]<used[j-1]){
            word[k]=j;++used[j];
            self(self,k+1,c+(U(1)<<(4*(j-1))),t|(U(j)<<(4*k)));
            --used[j];
        }
    };
    dfs(dfs,0,0,0);
    vector<Group> out;
    for(auto& [c,z]:h)if(z.n==3){
        string mu;for(U f=c;f;f>>=4)mu+=char('0'+(f&15));
        out.push_back({mu,z.t});
    }
    return out;
}
int id(int i,int j){return j*(j+1)/2+i;}
void certify(const string& s,Group& g){
    int n=s.size()/2,l=g.mu.size(),P=id(n,n)+1;
    array<vector<int>,3> H;
    for(int z=0;z<3;z++){
        H[z].assign(P,0);U t=g.t[z];vector<int> content(n);
        for(int r=0;r<n;r++){
            int a=s[2*r]-'0',v=s[2*r+1]-'0';
            vector<int>x(n+1);
            for(int c=a;c<v;c++){
                int j=t&15;t>>=4;assert(0<j&&j<=r+1);
                ++x[j];++content[j-1];
            }
            int sum=a;
            for(int i=0;i<=r+1;i++){
                sum+=x[i];H[z][id(i,r+1)]=sum+H[z][id(min(i,r),r)];
            }
        }
        assert(!t);
        for(int j=0;j<n;j++)assert(content[j]==(j<l?g.mu[j]-'0':0));
    }
    vector<int> pin;int u=0,v=0;
    for(int p=0;p<P;p++){
        int a=H[1][p]-H[0][p],b=H[2][p]-H[0][p];
        if(pin.empty()&&(a||b)){pin.push_back(p);u=a;v=b;}
        else if(pin.size()==1&&a*v!=b*u){pin.push_back(p);break;}
    }
    g.k=pin.size();assert(g.k);
    int mid=-1;
    if(g.k==1){
        int p=pin[0];array<pair<int,int>,3> order;
        for(int i=0;i<3;i++)order[i]={H[i][p],i};
        sort(order.begin(),order.end());mid=order[1].second;
        assert(order[0].first+order[2].first==2*order[1].first);
    }
    vector<int> ix(P,-1);int D=0;
    for(int j=1;j<n;j++)for(int i=1;i<min(j,l);i++){
        int p=id(i,j);
        if(find(pin.begin(),pin.end(),p)==pin.end())ix[p]=D++;
    }
    // H(i,j) with i>=l is fixed: the total content in larger letters is zero.
    const int dirs[3][4]={{1,0,1,1},{1,1,0,1},{0,1,-1,0}};
    vector<array<int,4>> tight;int edges=0,ends=0,idx=0;
    string key(4+(3*n*(n-1)/2+7)/8,0);
    key[0]=n;key[1]=l;key[2]=pin[0];key[3]=g.k==2?pin[1]:0;
    auto valid=[&](int i,int j){return 0<=i&&i<=j&&j<=n;};
    for(int j=0;j<=n;j++)for(int i=0;i<=j;i++)for(auto& d:dirs){
        int a=d[0],b=d[1],c=d[2],e=d[3];
        if(!valid(i+a,j+b)||!valid(i+c,j+e)||!valid(i+a+c,j+b+e))continue;
        array<int,4> p={id(i+a,j+b),id(i+c,j+e),id(i,j),id(i+a+c,j+b+e)};
        int mask=0;
        for(int z=0;z<3;z++){
            auto& h=H[z];int slack=h[p[0]]+h[p[1]]-h[p[2]]-h[p[3]];
            assert(slack>=0);if(slack)mask|=1<<z;
        }
        if(!mask){tight.push_back(p);key[4+idx/8]|=1<<(idx%8);}
        if(mask==1||mask==2||mask==4)edges|=mask;
        if(mask==3||mask==5||mask==6)ends|=7^mask;
        ++idx;
    }
    assert(idx==3*n*(n-1)/2);
    g.hull=g.k==2?edges==7:ends==(7^(1<<mid));
    auto it=certs.find(key);
    if(it!=certs.end()){g.code=it->second;return;}
    vector<Row>A;
    for(auto p:tight){
        Row x(D);
        for(int j=0;j<4;j++)if(ix[p[j]]>=0)x[ix[p[j]]]+=j<2?1:-1;
        if(any_of(x.begin(),x.end(),[](I a){return a!=0;}))A.push_back(move(x));
    }
    try{g.code=cone(move(A),D);}catch(const Large&){g.code=-2;}
    certs.emplace(move(key),g.code);
}
string digits(const vector<int>& x){string s;for(int a:x)if(a)s+=char('0'+a);return s;}
void scan(const vector<int>& v){
    int n=v.size(),N=accumulate(v.begin(),v.end(),0);vector<int>a(n);
    auto rec=[&](auto&& self,int i,int prev,int m)->void{
        if(m>N/2)return;
        if(i<n){
            for(int b=min(prev,v[i]);b>=0;b--){
                a[i]=b;self(self,i+1,b,m+v[i]-b);
            }
            return;
        }
        if(!m)return;
        int mask=0;for(int r=0;r<n;r++)mask|=(1<<v[r])-(1<<a[r]);
        int p[7]{};for(int j=1;j<=6;j++)p[j]=p[j-1]+((mask>>(j-1))&1);
        string s,aa=digits(a);
        for(int r=0;r<n;r++)if(v[r]>a[r]){
            s+=char('0'+p[a[r]]);s+=char('0'+p[v[r]]);
        }
        auto it=shapes.find(s);
        if(it==shapes.end())it=shapes.emplace(s,build(s)).first;
        for(auto& g:it->second){
            if(2*m==N&&aa<g.mu)continue;
            bool fresh=!g.k;
            if(fresh){certify(s,g);++ng;}
            auto& cnt=totals[{g.k,g.code,g.hull}];
            cnt[0]+=fresh;++cnt[1];++ns;
            if(fresh&&(g.code||!g.hull)&&shown++<12){
                cout<<"unclosed: inner/content/outer "<<aa<<" "<<g.mu<<" "<<digits(v)
                    <<" normalized "<<s<<" k/code/support "<<g.k<<"/"<<g.code<<"/"<<g.hull
                    <<" tableau words (first cell is low nibble): "<<hex
                    <<g.t[0]<<" "<<g.t[1]<<" "<<g.t[2]<<dec<<endl;
            }
        }
    };
    rec(rec,0,6,0);
}
int main(){
    for(int h:{5,6}){
        vector<int>q(h);
        auto go=[&](auto&& self,int i,int prev,int left)->void{
            if(i==h){
                vector<int>v(q[0]);for(int b:q)for(int j=0;j<b;j++)++v[j];
                scan(v);return;
            }
            for(int b=(i==0?9:1);b<=min(prev,left-(h-i-1));b++){
                q[i]=b;self(self,i+1,b,left-b);
            }
        };
        go(go,0,26,26);
        cout<<"through source height "<<h<<": "<<ns<<" triples, "<<ng<<" groups"<<endl;
    }
    for(auto& [k,c]:totals)cout<<"base dimension "<<k[0]<<", pinned cone code "<<k[1]
        <<", all hull supports "<<k[2]<<": "<<c[0]<<" groups, "<<c[1]<<" instances"<<endl;
    cout<<"distinct cone systems "<<certs.size()<<", simplex calls "<<lpcount
        <<", max Bland pivots "<<maxpiv<<endl;
    assert(ns==462132&&ng==65599);
}
'''
with TemporaryDirectory(prefix="ktt_") as tmp:
    w = Path(tmp)
    (w/"cert.cpp").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++", "-O3", "-std=c++17",
                    "cert.cpp", "-o", "cert"], cwd=w, check=True)
    subprocess.run([str(w/"cert")], cwd=w, check=True, timeout=278)
```
