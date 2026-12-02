```python
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
from time import monotonic
import gzip, shutil, subprocess

start = monotonic()
cert = Path("/tmp/mc7-ap5-ni_3y6b5")
inputs = [cert / "input.cnf.gz", cert / "proof.drup.gz"]
print("Certificate files:", [(p.name, p.stat().st_size if p.is_file() else None) for p in inputs],
      "checkers/compiler:", {x: shutil.which(x) for x in ("drat-trim", "g++", "clang++")}, flush=True)

def check(work):
    cnf, proof = work / "instance.cnf", work / "trace.drup"
    for src, dst in zip(inputs, (cnf, proof)):
        with gzip.open(src, "rb") as f, dst.open("wb") as g:
            shutil.copyfileobj(f, g, 1024 * 1024)
    h = sha256(cnf.read_bytes()).hexdigest()
    assert h == "cb8c416f439fb7a15cd7dea7066c768c977d0d7dfef57b00adc5f6c583ae0819"
    print("Matched unrestricted CNF SHA256:", h, "proof bytes:", proof.stat().st_size, flush=True)

    def run(args, seconds):
        try:
            r = subprocess.run(args, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=seconds)
            text = r.stdout.decode(errors="replace").replace("\r", "\n")
            print(text[-3500:], flush=True)
            return r.returncode, text
        except subprocess.TimeoutExpired as e:
            print("Checker timed out:", (e.stdout or b"")[-1500:].decode(errors="replace"), flush=True)
            return None, ""

    if shutil.which("drat-trim"):
        rc, text = run(["drat-trim", str(cnf), str(proof)], max(1, 268 - (monotonic()-start)))
        if rc == 0 and "s VERIFIED" in text:
            print("Independently verified unrestricted UNSAT by drat-trim.", flush=True)
            return
        if monotonic()-start > 215:
            return

    # Standalone RUP checker. It never searches. It may retain deleted binary
    # clauses and root implications: each was already proved from the input.
    src = work / "rup.cpp"
    src.write_text(r'''
#include <algorithm>
#include <charconv>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
struct W { int id, blocker; };
struct C { vector<int> v; bool live; };
struct Checker {
    int n;
    vector<signed char> val;
    vector<int> trail;
    size_t head=0;
    vector<vector<int>> bin;
    vector<vector<W>> watch;
    vector<C> db;
    unordered_multimap<uint64_t,int> ids;
    explicit Checker(int n):n(n),val(2*n),bin(2*n),watch(2*n) {}
    uint64_t key(const vector<int>& v) {
        uint64_t h=0;
        for(int x:v) {
            uint64_t t=x+UINT64_C(0x9e3779b97f4a7c15);
            t=(t^(t>>30))*UINT64_C(0xbf58476d1ce4e5b9);
            t=(t^(t>>27))*UINT64_C(0x94d049bb133111eb);
            h+=t^(t>>31);
        }
        return h;
    }
    bool put(int x) {
        if(val[x]) return val[x]>0;
        val[x]=1; val[x^1]=-1; trail.push_back(x); return true;
    }
    bool prop() {
        while(head<trail.size()) {
            int p=trail[head++];
            for(int q:bin[p]) if(!put(q)) return false;
            auto& ws=watch[p];
            size_t i=0, out=0, end=ws.size();
            while(i<end) {
                W w=ws[i++];
                if(!db[w.id].live) continue;
                if(val[w.blocker]>0) { ws[out++]=w; continue; }
                auto& v=db[w.id].v;
                if(v[0]==(p^1)) swap(v[0],v[1]);
                if(v[1]!=(p^1)) throw runtime_error("invalid watch");
                int other=v[0];
                if(val[other]<=0) {
                    size_t k=2;
                    while(k<v.size() && val[v[k]]<0) ++k;
                    if(k<v.size()) {
                        swap(v[1],v[k]); watch[v[1]^1].push_back({w.id,other}); continue;
                    }
                }
                ws[out++]={w.id,other};
                if(!put(other)) {
                    while(i<end) ws[out++]=ws[i++];
                    ws.resize(out); return false;
                }
            }
            ws.resize(out);
        }
        return true;
    }
    bool add(const vector<int>& c) {
        int a=-1,b=-1;
        for(int i=0;i<(int)c.size();++i) {
            if(val[c[i]]>0) return true;
            if(val[c[i]]==0) { if(a<0) a=i; else if(b<0) b=i; }
        }
        if(a<0) return false;
        if(b<0) return put(c[a]) && prop();
        if(c.size()==2) {
            bin[c[0]^1].push_back(c[1]); bin[c[1]^1].push_back(c[0]); return true;
        }
        int id=db.size();
        ids.emplace(key(c),id); db.push_back({c,true});
        auto& v=db.back().v;
        swap(v[0],v[a]); swap(v[1],v[b]);
        watch[v[0]^1].push_back({id,v[1]}); watch[v[1]^1].push_back({id,v[0]});
        return true;
    }
    void del(const vector<int>& c) {
        if(c.size()<3) return;
        auto r=ids.equal_range(key(c));
        for(auto it=r.first;it!=r.second;++it) {
            auto& x=db[it->second];
            if(x.v.size()==c.size() && is_permutation(c.begin(),c.end(),x.v.begin())) {
                x.live=false; vector<int>().swap(x.v); ids.erase(it); return;
            }
        }
    }
    bool rup(const vector<int>& c) {
        size_t mark=trail.size();
        bool ok=true;
        for(int x:c) if(!put(x^1)) { ok=false; break; }
        if(ok) ok=prop();
        while(trail.size()>mark) {
            int x=trail.back(); trail.pop_back(); val[x]=val[x^1]=0;
        }
        head=mark; return !ok;
    }
    void parse(const string& s, size_t i, vector<int>& c) {
        c.clear(); const char *p=s.data()+i,*e=s.data()+s.size();
        while(p<e) {
            while(p<e && (*p==' ' || *p=='\t' || *p=='\r')) ++p;
            if(p==e) break;
            int x=0; auto r=from_chars(p,e,x);
            if(r.ec!=errc()) throw runtime_error("bad integer");
            p=r.ptr;
            if(!x) {
                while(p<e && (*p==' ' || *p=='\t' || *p=='\r')) ++p;
                if(p!=e) throw runtime_error("trailing data");
                return;
            }
            if(x>n || x < -n) throw runtime_error("invalid literal");
            c.push_back(2*(abs(x)-1)+(x<0));
        }
        throw runtime_error("unterminated clause");
    }
};
int main(int argc,char** argv) {
    ifstream f(argv[1]), p(argv[2]); string s,t,u; int n=0,m=0;
    getline(f,s); istringstream hdr(s); hdr>>t>>u>>n>>m;
    if(t!="p" || u!="cnf" || n!=1837 || m!=11320) throw runtime_error("wrong CNF");
    Checker ck(n); vector<int> c;
    for(int i=0;i<m;++i) {
        if(!getline(f,s)) throw runtime_error("truncated CNF");
        ck.parse(s,0,c);
        if(!ck.add(c)) throw runtime_error("unexpected input root conflict");
    }
    long long line=0,adds=0;
    while(getline(p,s)) {
        ++line;
        if(s.empty()) continue;
        bool d=s[0]=='d';
        ck.parse(s,d?1:0,c);
        if(d) { ck.del(c); continue; }
        if(!ck.rup(c)) {
            cerr<<"NOT RUP at line "<<line<<" after "<<adds<<" verified additions: "<<s<<endl;
            return 2;
        }
        ++adds;
        if(!ck.add(c)) {
            cout<<"VERIFIED "<<line<<" "<<adds<<" "<<(c.empty()?0:1)<<endl;
            return 0;
        }
        if(adds%100000==0) cout<<"verified additions so far "<<adds<<endl;
    }
    cerr<<"No verified root conflict"<<endl; return 3;
}
''')
    exe = work / "rup"
    cc = shutil.which("g++") or shutil.which("clang++")
    if cc is None:
        print("Native checker unavailable.", flush=True)
        return
    subprocess.run([cc, "-O3", "-std=c++17", str(src), "-o", str(exe)], check=True)
    rc, text = run([str(exe), str(cnf), str(proof)], max(1, 270 - (monotonic()-start)))
    if rc != 0:
        return
    end, adds, implicit = map(int, next(x for x in text.splitlines() if x.startswith("VERIFIED ")).split()[1:])
    digest = sha256()
    count = 0
    with proof.open("rb") as f:
        for i, line in enumerate(f, 1):
            if line.strip() and not line.startswith(b"d"):
                digest.update(b" ".join(line.split()) + b"\n")
                count += 1
            if i == end:
                break
    assert count == adds
    if implicit:
        digest.update(b"0\n")
    print("Independent RUP verified through empty; additions including empty:", adds+implicit,
          "checked-prefix SHA256:", digest.hexdigest(), flush=True)

if all(p.is_file() for p in inputs):
    with TemporaryDirectory(prefix="mc7-rup-") as tmp:
        check(Path(tmp))
else:
    print("The prior trace did not persist; it must be regenerated for checking in the same run.", flush=True)
```
