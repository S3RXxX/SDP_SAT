#include <iostream>
#include <fstream>
#include <sstream>
#include <vector>
#include <array>
#include <string>
#include <cassert>
#include <cstdlib>
#include <cmath>
#include <algorithm>

#define V +

using namespace std;

typedef vector<int> VI;
typedef string literal;
typedef string clause;
typedef vector<array<int, 2>> TWS;

// data of the problem instance
int n;
int p;
VI t;               // flattened n*n, -1 = no edge
VI thresholds;      // flattened n*n, -1 = no threshold
int d_max;
TWS two_way_streets;
int n_twoways;


// SAT data
int n_vars = 0;
int n_clauses = 0;
ostringstream cnf;
// ofstream cnf;
ifstream sol;

literal lit(int v) { return to_string(v) + " "; }

literal operator-(const literal& l) {
  if (l[0] == '-') return l.substr(1);
  else             return "-" + l;
}

void add_clause(const clause& c) {
  //   cnf << c << "0" << endl;
  cnf << c << "0\n";
  ++n_clauses;
}

literal y(int i) { return lit(i); }

// AMO encodings (from queens lab)
// // Quadratic encoding
void add_amo_quadratic(const vector<literal>& z) {
  int N = z.size();
  for (int i1 = 0; i1 < N; ++i1)
    for (int i2 = i1 + 1; i2 < N; ++i2)
      add_clause(-z[i1] V -z[i2]);
}

// // Logarithmic encoding
void add_amo_log(const vector<literal>& z) {
  int N = z.size();
  if (N <= 1) return;
  int m = (int)ceil(log2(N));
  int first_aux = n_vars + 1;
  n_vars += m;
  for (int i = 0; i < N; ++i)
    for (int b = 0; b < m; ++b) {
      int aux = first_aux + b;
      bool bit = (i >> b) & 1;
      add_clause(bit ? (-z[i] V y(aux)) : (-z[i] V -y(aux)));
    }
}

// // Heule encoding
void add_amo_Heule(const vector<literal>& z) {
  int N = z.size();
  if (N <= 3) { add_amo_quadratic(z); return; }
  ++n_vars;
  literal aux = y(n_vars);
  vector<literal> left  = {z[0], z[1], aux};
  vector<literal> right;
  for (int i = 2; i < N; ++i) right.push_back(z[i]);
  right.push_back(-aux);
  add_amo_Heule(left);
  add_amo_Heule(right);
}

void add_amo(const vector<literal>& z) { 
  // add_amo_Heule(z);
  // add_amo_log(z);
  add_amo_quadratic(z);  // biggest AMO is size 2
}


// Order encoding for bounded integers in [0, M] (0...01...1)
int TRUE_VAR;
void init_true_var() {
  TRUE_VAR = ++n_vars;
  add_clause(lit(TRUE_VAR));   // force it true
}

literal leq(int base, int M, int t) {
  if (t < 0)  return -lit(TRUE_VAR);
  if (t >= M) return  lit(TRUE_VAR);
  return lit(base + t + 1);
}

// new integer variable w/ dom [0, M]
int new_int_var(int M) {
  int base = n_vars;
  n_vars += M;
  for (int tt = 0; tt + 1 < M; ++tt)
    add_clause(-leq(base, M, tt) V leq(base, M, tt + 1));
  return base;
}

int new_bool_var() { return ++n_vars; }

void leq_const(int base, int M, int value) { add_clause(leq(base, M, value)); }
void geq_const(int base, int M, int value) { add_clause(-leq(base, M, value - 1)); }
void eq_const (int base, int M, int value) { leq_const(base, M, value); geq_const(base, M, value); }

// cond -> (var == value)
void implies_eq_const(literal cond, int base, int M, int value) {
  add_clause(-cond V leq(base, M, value));
  add_clause(-cond V -leq(base, M, value - 1));
}

// target = min(A, B) respecting doms
void def_min(int target, int Mt, int A, int Ma, int B, int Mb) {
  for (int tt = 0; tt < Mt; ++tt) {
    add_clause(-leq(A, Ma, tt) V leq(target, Mt, tt));
    add_clause(-leq(B, Mb, tt) V leq(target, Mt, tt));
    add_clause(-leq(target, Mt, tt) V leq(A, Ma, tt) V leq(B, Mb, tt));
  }
}

// target = A + B respecting doms (target == min(A+B, Mc)).
void def_sum(int target, int Mc, int A, int Ma, int B, int Mb) {
  for (int k = 0; k < Mc; ++k) {
    int lo = max(0, k - Mb);
    int hi = min(Ma, k);
    // A<=i and B<=j -> target<=k
    for (int i = lo; i <= hi; ++i) {
      int j = k - i;
      add_clause(-leq(A, Ma, i) V -leq(B, Mb, j) V leq(target, Mc, k));
    }
    // target<=k -> A<=i or B<=j
    for (int i = -1; i <= Ma; ++i) {
      int j = (k - 1) - i;
      if (j < -1 || j > Mb) continue;
      add_clause(leq(A, Ma, i) V leq(B, Mb, j) V -leq(target, Mc, k));
    }
  }
}

// returns the offset for a new "integer" var counting the number of true literals in lits
int build_counter(const vector<literal>& lits) {
  int M = (int)lits.size();
  if (M == 0) return new_int_var(0);  // expect the unexpected
  int acc = new_int_var(1);
  add_clause(-leq(acc, 1, 0) V -lits[0]);
  add_clause( leq(acc, 1, 0) V  lits[0]);
  int accM = 1;
  for (int i = 1; i < M; ++i) {
    int bit = new_int_var(1);
    add_clause(-leq(bit, 1, 0) V -lits[i]);
    add_clause( leq(bit, 1, 0) V  lits[i]);
    int newM = accM + 1;
    int newAcc = new_int_var(newM);
    def_sum(newAcc, newM, acc, accM, bit, 1);
    acc = newAcc; accM = newM;
  }
  return acc;
}


VI floyd(VI F, int n) {
  // adapted from checker.cc to work w flattened
  for (int x = 0; x < n; ++x) assert(F[x*n+x] == 0);
  for (int k = 0; k < n; ++ k)
    for (int i = 0; i < n; ++i)
      for (int j = 0; j < n; ++j) {
        if (F[i*n+k] != -1 and F[k*n+j] != -1) {
          if (F[i*n+j] != -1)
            F[i*n+j] = min(F[i*n+j], F[i*n+k] + F[k*n+j]);
          else
            F[i*n+j] = F[i*n+k] + F[k*n+j];
        }
      }

  return F;
}


// struct for variables of the model (x, y, z)
struct Encoding {
  vector<int> dstk_base;        // index: (i*n+j)*(n+1)+k
  vector<int> y_var, z1_var, z2_var;   // one per two-way street
};

inline int DSTK_IDX(int i, int j, int k) { return (i*n + j)*(n + 1) + k; }

void build_base_encoding(Encoding& E, int Mdom) {
  
  // create "integer vars" for x (distance var)
  E.dstk_base.assign(n*n*(n+1), -1);
  for (int i = 0; i < n; ++i)
    for (int j = 0; j < n; ++j)
      E.dstk_base[DSTK_IDX(i,j,0)] = new_int_var(Mdom);

  // dstk(i,j,k+1) = min(dstk(i,j,k), dstk(i,k,k)+dstk(k,j,k))
  for (int k = 0; k < n; ++k)
    for (int i = 0; i < n; ++i)
      for (int j = 0; j < n; ++j) {
        int sumv = new_int_var(Mdom);
        def_sum(sumv, Mdom,
                E.dstk_base[DSTK_IDX(i,k,k)], Mdom,
                E.dstk_base[DSTK_IDX(k,j,k)], Mdom);
        int mv = new_int_var(Mdom);
        def_min(mv, Mdom,
                E.dstk_base[DSTK_IDX(i,j,k)], Mdom,
                sumv, Mdom);
        E.dstk_base[DSTK_IDX(i,j,k+1)] = mv;
      }

  // distances must not increase more than p%
  for (int i = 0; i < n; ++i)
    for (int j = 0; j < n; ++j)
      if (thresholds[i*n+j] != -1)
        leq_const(E.dstk_base[DSTK_IDX(i,j,n)], Mdom, thresholds[i*n+j]);

  // somehow initialize w info of matrix t that cannot be changed (0/1-ways and diagonals) 
  for (int i = 0; i < n; ++i)
    for (int j = 0; j < n; ++j) {
      if (i == j) { eq_const(E.dstk_base[DSTK_IDX(i,j,0)], Mdom, 0); continue; } // the diagonal must be 0
      bool is_two_way = (t[i*n+j] != -1 && t[j*n+i] != -1 && t[i*n+j] == t[j*n+i]);
      if (is_two_way) continue;  // below, using z1 and z2
      if (t[i*n+j] == -1) eq_const(E.dstk_base[DSTK_IDX(i,j,0)], Mdom, Mdom);
      else                eq_const(E.dstk_base[DSTK_IDX(i,j,0)], Mdom, t[i*n+j]);
    }

  // create y and z (z1 and z2)
  // y = "changed" = z1 or z2
  // z1 = "only ii->jj", z2 = "only jj->ii"
  E.y_var.assign(n_twoways, -1);
  E.z1_var.assign(n_twoways, -1);
  E.z2_var.assign(n_twoways, -1);
  for (int s = 0; s < n_twoways; ++s) {
    int ii = two_way_streets[s][0], jj = two_way_streets[s][1];
    int cost = t[ii*n+jj];

    int Yv = new_bool_var(), Z1v = new_bool_var(), Z2v = new_bool_var();
    E.y_var[s] = Yv; E.z1_var[s] = Z1v; E.z2_var[s] = Z2v;
    literal Y = lit(Yv), Z1 = lit(Z1v), Z2 = lit(Z2v);

    add_amo({Z1, Z2});          // only one direction can be removed
    add_clause(-Z1 V Y);        // z1 -> y
    add_clause(-Z2 V Y);        // z2 -> y
    add_clause(Z1 V Z2 V -Y);   // y -> z1 v z2

    implies_eq_const(-Z2, E.dstk_base[DSTK_IDX(ii,jj,0)], Mdom, cost);
    implies_eq_const( Z2, E.dstk_base[DSTK_IDX(ii,jj,0)], Mdom, Mdom);
    implies_eq_const(-Z1, E.dstk_base[DSTK_IDX(jj,ii,0)], Mdom, cost);
    implies_eq_const( Z1, E.dstk_base[DSTK_IDX(jj,ii,0)], Mdom, Mdom);
  }
}


struct SolveResult {
  bool sat = false;
  vector<int> val;   // val[varNum] in {-1,0,1}; only meaningful if sat
};


SolveResult run_kissat(const string& cnf_text, int total_vars) {
  {
    ofstream f("tmp.cnf");
    f << cnf_text;
  }

  system("kissat -q tmp.cnf > tmp.out 2>/dev/null");

  SolveResult res;
  res.sat = false;

  ifstream in("tmp.out");
  if (!in) return res;

  string line;

  // SAT / UNSAT ?
  // https://satcompetition.github.io/2026/output.html
  while (getline(in, line)) {
    if (line.size() < 2 || line[0] != 's') continue;

    if (line.rfind("s SATISFIABLE", 0) == 0) {
      res.sat = true;
    } else {
      res.sat = false;
    }
    break;
  }

  if (!res.sat) return res;

  // read assignment
  res.val.assign(total_vars + 1, 0);

  while (getline(in, line)) {
    if (line.empty() || line[0] != 'v') continue;

    istringstream iss(line.substr(1));
    int x;
    while (iss >> x) {
      if (x == 0) break;
      int var = abs(x);
      if (var <= total_vars)
        res.val[var] = (x > 0) ? 1 : -1;
    }
  }

  return res;
}

string assemble_cnf(const string& base_text, const string& extra_text, int nv, int nc) {
  ostringstream out;
  
  out << "p cnf " << nv << " " << nc << "\n";  // If reversed here no pipe needed
  out << base_text << extra_text;
  
  return out.str();
}

void read_instance() {
  // read
  cin >> n;
  t.assign(n*n, 0);
  for (int i = 0; i < n; ++i)
    for (int j = 0; j < n; ++j)
      cin >> t[i*n+j];
  cin >> p;

  // write (verify it was read correctly)
  cout << n << '\n';
  for (int i = 0; i < n; ++i) {
    for (int j = 0; j < n; ++j){
      cout << t[i*n+j];
      cout << "\t";
    }
      
    cout << '\n'; //endl;
  }
  cout << p;
  cout << endl;
}

int main(int argc, char** argv) {
  if (argc != 1) return 1;
  read_instance();

  // compute initial distance with Floyd-Warshall (wikipedia aproved) and because the checker do so
  auto initial_dist = floyd(t, n);
  float pnp1 = 1 + (p / 100.0f); // stands for p normalized plus one
  thresholds.assign(n*n, -1);
  for (int k = 0; k < n*n; ++k)
    if (initial_dist[k] != -1)
      thresholds[k] = int(initial_dist[k] * pnp1);
      // to check distances I only need the int (truncated)

  int max_dist = thresholds[0];
  for (int v : thresholds) if (v > max_dist) max_dist = v;
  if (max_dist == -1) {
    cout << 0 << endl;
    return 0;
}

  d_max = max_dist;

  // I only want to worry about the 2-way streets so...
  for (int i = 0; i < n; ++i)
    for (int j = i+1; j < n; ++j)
      if (t[i*n+j] != -1 && t[j*n+i] != -1) {
        if (t[i*n+j] == t[j*n+i]) two_way_streets.push_back({i, j});
        else cerr << "some t_ij diff from t_ji at i " << i << " j " << j;
      }
  n_twoways = (int)two_way_streets.size();

  if (n_twoways == 0) { cout << 0 << endl; return 0; }

  int Mdom = d_max + 1;

  init_true_var();
  Encoding E;
  build_base_encoding(E, Mdom);

  string base_text = cnf.str();
  int n_vars_base = n_vars;
  int n_clauses_base = n_clauses;



  //////////////////////////
  // // seq search
  // // search the max number of streets that can be changed
  // vector<int> best_val;
  // int K=-1;
  // SolveResult r;
  // r.sat = true;
  // while (r.sat) {
  //   K++;
  //   // cout << "Trying K=" << K << "..." << endl;

  //   n_vars = n_vars_base;
  //   n_clauses = n_clauses_base;
  //   cnf.str("");
  //   cnf.clear();

  //   vector<literal> ys;
  //   ys.reserve(n_twoways);
  //   for (int s = 0; s < n_twoways; ++s) ys.push_back(lit(E.y_var[s]));
  //   int cnt_base = build_counter(ys);
  //   geq_const(cnt_base, n_twoways, K);

  //   string extra = cnf.str();
  //   string full = assemble_cnf(base_text, extra, n_vars, n_clauses);

  //   r = run_kissat(full, n_vars);

  //   if (r.sat) { best_val = r.val;} 
  // }
  // K--;
  // cout << "Max K=" << K << endl;


  ///////////////////////


  // binary search the max number of streets that can be changed
  int lo = 0, hi = n_twoways, best = -1;
  vector<int> best_val;

  while (lo <= hi) {
    int K = (lo + hi) / 2;

    n_vars = n_vars_base;
    n_clauses = n_clauses_base;
    cnf.str(""); cnf.clear();

    vector<literal> ys;
    ys.reserve(n_twoways);
    for (int s = 0; s < n_twoways; ++s) ys.push_back(lit(E.y_var[s]));
    int cnt_base = build_counter(ys);
    geq_const(cnt_base, n_twoways, K);

    string extra = cnf.str();
    string full = assemble_cnf(base_text, extra, n_vars, n_clauses);

    SolveResult r = run_kissat(full, n_vars);
    if (r.sat) { best = K; best_val = r.val; lo = K + 1; }
    else       { hi = K - 1; }
  }

  assert(best >= 0);   // K=0 <-> no changes (always feasible)

  /////////////////////

  int n_changed = 0;
  for (int s = 0; s < n_twoways; ++s) {
    int z1v = best_val[E.z1_var[s]];
    int z2v = best_val[E.z2_var[s]];
    if (z1v == 1) {
      cout << two_way_streets[s][0] << ' ' << two_way_streets[s][1] << '\n';
      ++n_changed;
    } else if (z2v == 1) {
      cout << two_way_streets[s][1] << ' ' << two_way_streets[s][0] << '\n';
      ++n_changed;
    }
  }
  cout << n_changed << endl;
  return 0;
}