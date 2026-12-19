```python
from pathlib import Path
import shutil
import subprocess

work = Path("egz25_caps_2n9712pz").resolve()
base = (work / "census.cpp").read_text().split("int main(){")[0]
src = r'''
struct Profile {
    array<int,13> card{};
    unsigned zero=0;
};
vector<Profile> outer[13];
bool weaker(const Profile& p,const Profile& q,int n){
    if(p.zero&~q.zero)return false;
    for(int j=0;j<=n;j++)if(p.card[j]>q.card[j])return false;
    return true;
}
void record_outer(int n,const DP& dp){
    Profile p;
    for(int j=0;j<=n;j++){
        p.card[j]=pc(dp[j]);
        if(j%3==0 && (dp[j]&1))p.zero|=1u<<j;
    }
    auto& v=outer[n];
    for(const auto& q:v)if(weaker(q,p,n))return;
    v.erase(remove_if(v.begin(),v.end(),[&](const Profile& q){return weaker(p,q,n);}),v.end());
    v.push_back(p);
}
void gen_outer(const V& s,int pos,int n,const DP& dp){
    record_outer(n,dp);
    if(n==12)return;
    for(int h=pos;h<(int)s.size();h++){
        DP q=dp;append(q,n,s[h]);gen_outer(s,h+1,n+1,q);
    }
}
struct Rule {
    array<int,16> need;
    unsigned zero=0;
    Rule(){need.fill(82);}
};
// To exclude an A template, it must pass the test for EVERY retained rule.
bool harder(const Rule& p,const Rule& q){
    if(p.zero&~q.zero)return false;
    for(int i=0;i<16;i++)if(p.need[i]<q.need[i])return false;
    return true;
}
vector<Rule> rules(int a,int b,int c,bool two){
    vector<Rule> out;
    for(const auto& B:outer[b])for(const auto& C:outer[c]){
        Rule p;
        for(int t: {12,15}){
            if(t==12 && !two)continue;
            for(int j=0;j<=b;j++)for(int l=0;l<=c;l++){
                int i=t-j-l;
                if(i<0 || i>a || (j-l)%3)continue;
                assert((i-j)%3==0);
                int bc=max(B.card[j],C.card[l]);
                if(B.card[j]+C.card[l]>81)bc=81;
                // |A_i|+|B_j+C_l|>81 forces a horizontal zero sum.
                p.need[i]=min(p.need[i],82-bc);
                if(((B.zero>>j)&(C.zero>>l)&1u)!=0)p.zero|=1u<<i;
            }
        }
        bool old=false;
        for(const auto& q:out)if(harder(q,p)){old=true;break;}
        if(old)continue;
        out.erase(remove_if(out.begin(),out.end(),[&](const Rule& q){return harder(p,q);}),out.end());
        out.push_back(p);
    }
    return out;
}
bool covered(int n,const DP& dp,const vector<Rule>& r){
    int sizes[16]{};
    unsigned zeros=0;
    for(int i=0;i<=min(n,15);i++){
        sizes[i]=pc(dp[i]);
        if(dp[i]&1)zeros|=1u<<i;
    }
    for(const Rule& p:r){
        if(p.zero&zeros)continue;
        bool hit=false;
        for(int i=0;i<=min(n,15);i++)if(sizes[i]>=p.need[i]){hit=true;break;}
        if(!hit)return false;
    }
    return true;
}
long long choosev[22][22];
struct Scan {
    int a,capid=0;
    vector<Rule> r;
    ofstream left;
    long long pass=0,fail=0,nodes=0,bysize[22]{};
    void go(const V& s,int pos,int n,unsigned dup,const DP& dp){
        nodes++;
        if(covered(n,dp,r)){
            pass+=choosev[s.size()-pos][a-n];
            return;
        }
        if(n==a){
            ++fail;++bysize[s.size()];
            if(fail<=100000)left<<capid<<" "<<dup<<"\n";
            return;
        }
        for(int h=pos;h<=(int)s.size()-(a-n);h++){
            DP q=dp;append(q,n,s[h]);go(s,h+1,n+1,dup|(1u<<h),q);
        }
    }
};
int main(){
    init();
    for(int i=0;i<=21;i++){
        choosev[i][0]=choosev[i][i]=1;
        for(int j=1;j<i;j++)choosev[i][j]=choosev[i-1][j-1]+choosev[i-1][j];
    }
    DP empty{};empty[0]=1;record_outer(0,empty);
    ifstream in("caps.txt");assert(in.good());
    vector<V> four;
    int d,n;
    while(in>>d>>n){
        V s(n);for(int& x:s)in>>x;
        if(n<=12){
            DP dp=empty;int m=0;for(int x:s)append(dp,m++,x);
            gen_outer(s,0,n,dp);
        }
        if(d==4)four.push_back(s);
    }
    assert(!four.empty());
    cout<<"Pareto-minimal outer signatures at lengths 0..12:";
    for(const auto& v:outer)cout<<" "<<v.size();
    cout<<endl;
    ifstream cases("cases.txt");
    int a,b,c,two;
    while(cases>>a>>b>>c>>two){
        Scan scan;scan.a=a;scan.r=rules(a,b,c,two);
        string name=to_string(a)+"_"+to_string(b)+"_"+to_string(c)+"_"+to_string(two);
        scan.left.open("left_"+name+".txt");
        long long total=0;
        for(int id=0;id<(int)four.size();id++){
            const V& s=four[id];n=s.size();
            if(n>a || 2*n<a)continue;
            total+=choosev[n][a-n];
            DP dp=empty;int m=0;for(int x:s)append(dp,m++,x);
            scan.capid=id;scan.go(s,0,n,0,dp);
        }
        assert(scan.pass+scan.fail==total);
        cout<<name<<" rules="<<scan.r.size()<<" A_templates="<<total
            <<" nodes="<<scan.nodes<<" unresolved="<<scan.fail;
        for(int h=5;h<=20;h++)if(scan.bysize[h])cout<<" "<<h<<":"<<scan.bysize[h];
        cout<<endl;
    }
}
'''
profiles = [(23,2,0),(22,3,0),(21,3,1),(20,4,1),(19,4,2),(18,7,0),
            (18,5,2),(17,8,0),(16,8,1),(15,9,1),(13,12,0)]
cases = {p+(0,) for p in profiles}
for p in profiles:
    for t in ((3,0,0),(0,3,0),(0,0,3),(1,1,1)):
        if all(x>=y for x,y in zip(p,t)):
            cases.add(tuple(sorted((x-y for x,y in zip(p,t)), reverse=True))+(1,))
assert len(cases)==32
(work/"cases.txt").write_text("".join("%d %d %d %d\n" % p for p in sorted(cases)))
(work/"layers.cpp").write_text(base+src)
cc = shutil.which("g++") or shutil.which("clang++")
subprocess.run([cc,"-O3","-std=c++17","layers.cpp","-o","layers"],
               cwd=work,check=True,timeout=40)
subprocess.run(["./layers"],cwd=work,check=True,timeout=245)
```
