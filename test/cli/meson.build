# The command-line tools against golden outputs, exit statuses and schemas.

test('harness_controls', python3, args: [files('check_harness_controls.py')])
test('norm_bounded_profile_stages', python3,
  args: [files('check_normalization_profiles.py'), exe['tlsfnorm'], exe['tlsf2ltl']])

test('precedence_110', python3,
  args: [files('check_precedence_110.py'), exe['tlsf2ltl'], exe['tlsf2tlsf']],
  timeout: 60)
printer_check = [files('check_printer.py'), exe['tlsf2ltl'], exe['tlsf2tlsf']]
test('printer_roundtrip', python3, args: printer_check + [printer_pairs, meson.global_build_root()],
  timeout: 180)
test('deep_chains', python3, args: [files('check_deep_chains.py'), exe['tlsf2ltl'], exe['tlsf2tlsf']])
if get_option('printer_corpus') != ''
  test('printer_corpus', python3, suite: 'corpus', is_parallel: false,
    args: printer_check + ['--corpus', get_option('printer_corpus')], timeout: 7200)
endif
test('case_boundaries_110', python3,
  args: [files('check_case_boundaries_110.py'), exe['tlsf2ltl'], exe['tlsf2tlsf']],
  timeout: 60)
test('scoping_110', python3,
  args: [files('check_scoping_110.py'), exe['tlsf2ltl']], timeout: 60)
# tlsfobf (#145): every mode and two seeds per input, against tlsf2tlsf and
# tlsfinfo; then the command line's help and error handling.
test('obfuscate_roundtrip_145', python3,
  args: [files('check_obfuscation.py'), exe['tlsfobf'], exe['tlsf2tlsf'],
         exe['tlsfinfo'],
         files('../fixtures/arbiter_simple.tlsf', '../fixtures/encoded_fold.tlsf',
               cases / 'defs.tlsf', cases / 'expand_demo.tlsf',
               cases / 'enum_demo.tlsf', cases / 'enum_wildcards_strict.tlsf',
               cases / 'pattern_v12.tlsf', cases / 'sets_v12.tlsf',
               cases / 'aliases_v12.tlsf', cases / 'recursion.tlsf',
               cases / 'ranges.tlsf', cases / 'strong_bounds_v12.tlsf',
               cases / 'finite-next.tlsf', cases / 'fdelay_demo.tlsf',
               cases / 'mutual_exclusion.tlsf', cases / 'gr1_strict_multi.tlsf',
               cases / 'definition-strict-assert.tlsf',
               '../fixtures/printer/guarded.tlsf')],
  timeout: 300)
test('obfuscate_roundtrip_distinct_145', python3,
  args: [files('check_obfuscation.py'), exe['tlsfobf'], exe['tlsf2tlsf'],
         exe['tlsfinfo'], '--distinct', files('../fixtures/obfuscate_every.tlsf')],
  timeout: 120)
test('obfuscate_cli_145', python3,
  args: [files('check_obfuscation_cli.py'), exe['tlsfobf'],
         files('../fixtures/obfuscate_every.tlsf')])
test('target_adaptation', python3,
  args: [files('check_target_adaptation.py'), exe['tlsf2ltl']])
test('reference_semantics_and_oracle_guard', python3,
  args: [files('../../tools/golden/test_gates.py')], timeout: 60)
test('proof_source_references', python3,
  args: [files('check_proof_references.py'), meson.project_source_root()])
test('proof_reference_controls', python3,
  args: [files('check_proof_reference_controls.py')])
test('lean_ci_controls', python3, args: [files('check_lean_ci.py')])
test('checked_arithmetic_cli_115', python3,
  args: [files('check_checked_arithmetic.py'), exe['tlsf2ltl'], exe['tlsf2tlsf'],
         exe['tlsfnorm']], timeout: 120)
test('integer_literal_cli_116', python3,
  args: [files('check_integer_literal.py'), exe['tlsf2ltl'], exe['tlsf2tlsf'],
         exe['tlsfnorm']], timeout: 120)
test('next_strength_cli_117', python3,
  args: [files('check_next_strength.py'), exe['tlsf2ltl'], exe['tlsfnorm']],
  timeout: 120)
foreach pre_pass : ['pre-weak', 'pre-spine-split', 'pre-safe']
  test('next_strength_122_' + pre_pass.underscorify(), python3,
    args: [files('check_next_strength.py'), exe['tlsf2ltl'], exe['tlsfnorm'],
           '--pre-passes', pre_pass], timeout: 120)
endforeach
test('bench_matrix_setup_failure', python3,
  args: [files('check_bench_matrix.py'),
         meson.project_source_root() / 'bench/bench.sh', meson.project_build_root()])
test('bench_basename_last_wins', python3,
  args: [files('check_bench_baseline.py'),
         meson.project_source_root() / 'bench/bench.sh', meson.project_build_root()])
test('frontend_provenance', python3,
  args: [files('test_frontend_provenance.py'),
         '--tlsf2tlsf', exe['tlsf2tlsf'],
         '--tlsfinfo', exe['tlsfinfo'],
         '--tlsf2ltl', exe['tlsf2ltl']],
  timeout: 60,
)


# ---------------------------------------------------------------------------
# Integration / regression tests (golden-output diffs)
#
# Self-contained: a representative set of SYNTCOMP TLSF specs lives under
# test/fixtures/cases/ with their expected tool output.  No external tools (syfco,
# an external solver) are needed, so these run anywhere — including CI.
# ---------------------------------------------------------------------------

check = files('check.sh')
xfail = files('expect_fail.sh')
check_fail_stderr = files('check_fail_stderr.sh')
check_status = files('check_status.sh')
check_solve_wrapper = files('check_solve_wrapper.sh')
check_output_dir = files('check_output_dir.sh')
check_output_dir_fail = files('check_output_dir_fail.sh')
check_version = files('check_version.sh')

foreach name, tool : exe
  test('version_' + name, check_version, args: [name, tool])
endforeach
if research_tools
  test('compose_solver_command', python3,
    args: [files('check_compose_solver.py'), exe['tlsfcompose']])
  test('review_definition_and_finite_next', python3,
    args: [files('check_review_regressions.py'), exe['tlsf2ltl'],
           exe['tlsfresidual'], exe['tlsfcompose'], exe['tlsfnorm'],
           files(cases / 'definition-assumption.tlsf'),
           files(cases / 'finite-next.tlsf')])
  foreach name : ['definition-future', 'definition-preset',
                  'definition-strict-assert', 'definition-guarantee-use',
                  'definition-preset-use', 'delayed-definition-future',
                  'finite-cluster-end', 'sections', 'definition-register-use',
                  'invariant-assumption', 'nondefinition-sections', 'substitution-schedule',
                  'finite-registers', 'target-moore-mealy', 'phase-b-support',
                  'finite-adaptation', 'temporal-guards', 'scheduler-guards',
                  'implicit-input-invariant', 'implicit-input-adaptation',
                  'finite-adaptation-doc']
    test('exactness_' + name, python3,
      args: [files('check_exactness_guards.py'), exe['tlsf2ltl'],
             exe['tlsfresidual'], exe['tlsfcompose'], exe['tlsftemplates'],
             exe['tlsfbenchgraph'], phase_b_probe,
             cases, name])
  endforeach
  test('tlsfbenchgraph_schema', files('check_benchgraph_schema.sh'),
    args: [exe['tlsfbenchgraph'],
           files(cases / 'normalization_match.tlsf')])
  test('automata_study_bundle', files('check_automata_study.sh'),
    args: [files(scripts / 'automata_study.py'), exe['tlsfnorm'],
           exe['tlsf2ltl'], exe['tlsfinfo'], exe['tlsfbenchgraph'],
           fake_automata_generator,
           files(cases / 'normalization_match.tlsf')])
endif

# Cases converted with `tlsf2ltl` (default, minimal parentheses).
ltl_cases = [
  'Patterns_Uright_uright02',
  'Patterns_Uright_uright06',
  'Patterns_GFand_gfand01',
  'Patterns_GFand_gfand05',
  'Random_Lydia_case_03_50_05',
  'Two-player-Game_Nim_nim_02_System-first_nim_02_02',
]

foreach c : ltl_cases
  test('ltl_' + c, check,
    args: [
      files(cases / c + '.ltl'),
      exe['tlsf2ltl'],
      files(cases / c + '.tlsf'),
    ])
endforeach

# Targeted feature tests.
foreach c : ['simple', 'latch', 'const']
  test('mealy2moore_' + c, check,
    args: [files(cases / 'mealy2moore_' + c + '.out.aag'),
           exe['mealy2moore'],
           files(cases / 'mealy2moore_' + c + '.in.aag')])
endforeach

test('ltl_full_parens', check,
  args: [files(cases / 'Patterns_Uright_uright06.full.ltl'),
         exe['tlsf2ltl'], '--parenthesize',
         files(cases / 'Patterns_Uright_uright06.tlsf')])

# Output dialects (--format) and formula transformations.
test('ltl_syfco64_simplification', python3,
  args: [files('check_syfco64.py'), exe['tlsf2ltl'], files(cases / 'syfco64.tsv')],
  timeout: 120)
test('norm_syfco64_restrictions', check_status,
  args: ['1', files(cases / 'empty'), files(cases / 'syfco64_norm.stderr'),
         exe['tlsfnorm'], '--passes', 'nnf,no-release,no-globally',
         files(cases / 'nnf_m_v12.tlsf')], timeout: 4)

foreach t : [['ltl_format_ltl', 'ltlfmt', ['--format', 'ltl']],
             ['ltl_format_latex', 'latex', ['--format', 'latex']],
             ['ltl_strong_simplify', 's1', ['--strong-simplify']],
             ['ltl_no_derived', 'nd', ['--no-derived']],
             ['ltl_no_release', 'nr', ['--no-release']],
             ['ltl_no_strong_release', 'nsr', ['--no-strong-release']]]
  test(t[0], check,
    args: [files(cases / 'operators.' + t[1] + '.ltl'), exe['tlsf2ltl']] +
          t[2] + [files(cases / 'operators.tlsf')])
endforeach

# Environment fairness: scalar + parameterized bus inputs, preserved existing
# assumptions, rewrites and safety/liveness guarantee selection.
test('ltl_fair_environment', check,
  args: [files(cases / 'fair_environment.ltl'), exe['tlsf2ltl'],
         '--fair-environment', files(cases / 'fair_environment.tlsf')])
test('ltl_fair_environment_no_finally', check,
  args: [files(cases / 'fair_environment.no_finally.ltl'), exe['tlsf2ltl'],
         '--fair-environment', '--no-finally',
         files(cases / 'fair_environment.tlsf')])
test('ltl_fair_environment_safety', check,
  args: [files(cases / 'fair_environment.safety.ltl'), exe['tlsf2ltl'],
         '--fair-environment', '--safety',
         files(cases / 'fair_environment.tlsf')])
test('ltl_fair_environment_liveness', check,
  args: [files(cases / 'fair_environment.liveness.ltl'), exe['tlsf2ltl'],
         '--fair-environment', '--liveness',
         files(cases / 'fair_environment.tlsf')])
test('tlsf_fair_environment', check,
  args: [files(cases / 'fair_environment.reemit.tlsf'), exe['tlsf2tlsf'],
         '--fair-environment', files(cases / 'fair_environment.tlsf')])
test('tlsf_fair_environment_basic', check,
  args: [files(cases / 'fair_environment.basic.tlsf'), exe['tlsf2tlsf'],
         '--fair-environment', '--basic',
         files(cases / 'fair_environment.tlsf')])
test('ltl_fair_environment_no_inputs', check,
  args: [files(cases / 'fair_environment_no_inputs.ltl'), exe['tlsf2ltl'],
         '--fair-environment',
         files(cases / 'fair_environment_no_inputs.tlsf')])
test('tlsf_fair_environment_no_inputs', check,
  args: [files(cases / 'fair_environment_no_inputs.reemit.tlsf'),
         exe['tlsf2tlsf'], '--fair-environment',
         files(cases / 'fair_environment_no_inputs.tlsf')])

foreach tool : [['tlsf2ltl', exe['tlsf2ltl'],
                 files(cases / 'fair_environment_ltl.stderr')],
                ['tlsf2tlsf', exe['tlsf2tlsf'],
                 files(cases / 'fair_environment_tlsf.stderr')]]
  test(tool[0] + '_fair_environment_finite', check_status,
    args: ['1', files(cases / 'empty'), tool[2], tool[1],
           '--fair-environment', files(cases / 'finite_wm.tlsf')])
  test(tool[0] + '_fair_environment_finite_override', check_status,
    args: ['1', files(cases / 'empty'), tool[2], tool[1],
           '--fair-environment', '--overwrite-semantics', 'Finite,Mealy',
           files(cases / 'fair_environment.tlsf')])
endforeach

# Finite (ltlxba-fin): W/M auto-eliminated, weak X vs strong X[!] preserved.
test('ltl_finite_wm', check,
  args: [files(cases / 'finite_wm.ltl'),
         exe['tlsf2ltl'], files(cases / 'finite_wm.tlsf')])

# Bounded temporal operators G[i:j] / F[i:j].
test('ltl_ranges', check,
  args: [files(cases / 'ranges.ltl'),
         exe['tlsf2ltl'], files(cases / 'ranges.tlsf')])

test('tlsf_ranges_reemit', check,
  args: [files(cases / 'ranges.reemit.tlsf'),
         exe['tlsf2tlsf'], files(cases / 'ranges.tlsf')])

# 'M' (strong-release keyword) reused as a parameter name and atom.
test('ltl_ident_m', check,
  args: [files(cases / 'ident_m.ltl'),
         exe['tlsf2ltl'], files(cases / 'ident_m.tlsf')])

foreach c : ['ident_m_signal', 'ident_m_formal',
             'ident_m_enum', 'ident_m_quantifier']
  test('ltl_' + c, check,
    args: [files(cases / c + '.ltl'),
           exe['tlsf2ltl'], files(cases / c + '.tlsf')])
endforeach
test('ltl_ident_m_function', check,
  args: [files(cases / 'ident_m_function.ltl'), exe['tlsf2ltl'],
         files(cases / 'ident_m_function.tlsf')])

test('err_infix_m_v12', check_fail_stderr,
  args: [files(cases / 'bad_infix_m.stderr'), exe['tlsf2ltl'],
         files(cases / 'bad_infix_m.tlsf')])

test('ltl_precedence_v12', check,
  args: [files('../fixtures/scoping110/precedence_v12.ltl'), exe['tlsf2ltl'],
         '--parenthesize', files(cases / 'precedence_v12.tlsf')])

# The ltl dialect, since the spec declares @a (see ltlxba_rejects_primes).
test('ltl_sets_v12', check,
  args: [files(cases / 'sets_v12.ltl'), exe['tlsf2ltl'], '--format', 'ltl',
         files(cases / 'sets_v12.tlsf')])
# TLSF v1.2 has big (+) and (*) but no big (-).
test('err_big_setminus_v12', check_fail_stderr,
  args: [files(cases / 'big_setminus.stderr'), exe['tlsf2ltl'],
         files(cases / 'big_setminus.tlsf')])
test('tlsf_sets_v12_reemit', check,
  args: [files(cases / 'sets_v12.reemit.tlsf'), exe['tlsf2tlsf'],
         files(cases / 'sets_v12.tlsf')])
test('ltl_aliases_v12', check,
  args: [files(cases / 'aliases_v12.ltl'), exe['tlsf2ltl'],
         files(cases / 'aliases_v12.tlsf')])
test('ltl_strong_bounds_v12', check,
  args: [files(cases / 'strong_bounds_v12.ltl'), exe['tlsf2ltl'],
         files(cases / 'strong_bounds_v12.tlsf')])
test('ltl_pattern_v12', check,
  args: [files(cases / 'pattern_v12.ltl'), exe['tlsf2ltl'],
         files(cases / 'pattern_v12.tlsf')])
test('err_pattern_conflict_v12', check_fail_stderr,
  args: [files('../fixtures/scoping110/pattern_conflict_v12.stderr'), exe['tlsf2ltl'],
         files(cases / 'pattern_conflict_v12.tlsf')])

test('ltl_nnf_m_v12', check,
  args: [files(cases / 'nnf_m_v12.nnf.ltl'), exe['tlsf2ltl'], '--nnf',
         files(cases / 'nnf_m_v12.tlsf')])
test('ltl_nnf_m_lowered_v12', check,
  args: [files(cases / 'nnf_m_v12.nsr.ltl'), exe['tlsf2ltl'], '--nnf',
         '--no-strong-release', files(cases / 'nnf_m_v12.tlsf')])
test('tlsf_nnf_m_v12', check,
  args: [files(cases / 'nnf_m_v12.norm.tlsf'), exe['tlsfnorm'],
         '--passes', 'nnf', files(cases / 'nnf_m_v12.tlsf')])
test('tlsf_nnf_m_roundtrip_v12', files('check_roundtrip.sh'),
  args: [exe['tlsfnorm'], exe['tlsf2ltl'],
         files(cases / 'nnf_m_v12.tlsf')])

# enum definitions: typed-bus declaration, bus == LABEL bit match, and the
# implicit validity invariant.
test('ltl_enum', check,
  args: [files(cases / 'enum_demo.ltl'),
         exe['tlsf2ltl'], files(cases / 'enum_demo.tlsf')])
test('ltl_enum_wildcards_strict', check,
  args: [files(cases / 'enum_wildcards_strict.ltl'),
         exe['tlsf2ltl'], files(cases / 'enum_wildcards_strict.tlsf')])
test('err_enum_width', xfail,
  args: [exe['tlsf2ltl'], files(cases / 'err_enum_width.tlsf')])

check_wl = files('check_wl.sh')   # normalizes embedded paths to basenames
check_contains = files('check_contains.sh')  # asserts output matches a regex

# Re-emission keeps the enum declaration and the typed signal, whose implicit
# validity formula the parser adds again; then the fixed point.
# cases/enum_demo.basic.tlsf is the earlier printing, which dropped the
# declaration and no longer expands; it stays as a frozen native-reduction
# input.
foreach source : [files(cases / 'enum_demo.tlsf'),
                  files('../fixtures/printer/enum_demo.reemit.tlsf')]
  test('tlsf_enum_reemit', check,
    args: [files('../fixtures/printer/enum_demo.reemit.tlsf'),
           exe['tlsf2tlsf'], source])
endforeach

if research_tools
# The obligation census: a stable schema, and the counts a two-client arbiter
# must produce.
test('obligation_census', files('check_obligation_census.sh'),
  args: [exe['tlsftemplates'], files(cases / 'arbiter1formula.nnfbool.tlsf')])

# tlsftemplates (M5): certify CSNF for template blocks + soundness declines.
foreach t : [['tmpl_definition', 'def_demo'],
             ['tmpl_round_robin', 'roundrobin2'],
             ['tmpl_guarded_next', 'gnext_one_sided'],
             ['tmpl_set_reset', 'gnext_demo'],
             ['tmpl_toggle', 'toggle_demo'],
             ['tmpl_fixed_delay', 'fdelay_demo']]
  test(t[0], check_wl,
    args: [files(cases / t[1] + '.csnf'), exe['tlsftemplates'],
           '--certify', '--solve', '--format', 'csnf',
           files(cases / t[1] + '.tlsf')])
endforeach
foreach t : [['tmpl_set_reset_declined', 'gnext_unsafe'],
             ['tmpl_set_reset_strong_finite_declined', 'gnext_strong_fin'],
             ['tmpl_toggle_strong_finite_declined', 'toggle_strong_fin'],
             ['tmpl_fixed_delay_declined', 'fdelay_blocked'],
             ['tmpl_fixed_delay_strong_finite_declined', 'fdelay_strong_fin'],
             ['tmpl_delayed_def_strong_finite_declined', 'ddef_strong_fin']]
  test(t[0], check_wl,
    args: [files(cases / t[1] + '.csnf'), exe['tlsftemplates'],
           '--certify', '--format', 'csnf', files(cases / t[1] + '.tlsf')])
endforeach
# Template-coverage expansion: free-liveness family, reaction, delayed-def,
# fair arbiter — each with a solved and a declined (non-free / non-exclusive) case.
foreach name : ['reach_free', 'reach_blocked', 'persist_free', 'reaction_ok',
                'reaction_multi', 'reaction_unsafe', 'ddef_demo',
                'response_free', 'response_blocked', 'inv_const',
                'inv_skolem', 'inv_multi', 'inv_decline', 'inv_valid',
                'dbuchi_switch', 'dbuchi_switch_finite']
  test('tmpl_' + name, check_wl,
    args: [files(cases / name + '.csnf'), exe['tlsftemplates'],
           '--certify', '--solve', '--format', 'csnf',
           files(cases / name + '.tlsf')])
endforeach
test('tmpl_arbiter', check_wl,
  args: [files(cases / 'arbiter2.csnf'), exe['tlsftemplates'],
         '--certify', '--solve', '--format', 'csnf',
         files(cases / 'arbiter2.tlsf')])
# CLI option coverage: --list-templates, --template/--templates filter, --param.
test('tmpl_list_templates', check,
  args: [files(cases / 'tmpl_list_templates.txt'), exe['tlsftemplates'],
         '--list-templates'])
test('tmpl_template_filter', check_wl,
  args: [files(cases / 'reaction_ok.csnf'), exe['tlsftemplates'],
         '--template', 'reaction', '--certify', '--solve', '--format', 'csnf',
         files(cases / 'reaction_ok.tlsf')])
test('tmpl_templates_filter', check_wl,
  args: [files(cases / 'reaction_ok.csnf'), exe['tlsftemplates'],
         '--templates', 'reaction', '--certify', '--solve', '--format', 'csnf',
         files(cases / 'reaction_ok.tlsf')])
test('tmpl_param', check_wl,
  args: [files(cases / 'tmpl_param_demo.csnf'), exe['tlsftemplates'],
         '--param', 'n=5', '--param', 'k=2',
         '--certify', '--solve', '--format', 'csnf',
         files(cases / 'param_demo.tlsf')])
# match-normalize (PR3/PR4): equivalence-preserving recognition normalization
# recognizes a guarded-next candidate and certifies a mutex. The shared output
# keeps the guarded-next block unsolved.
test('tmpl_match_normalize', check,
  args: [files(cases / 'normalization_patterns.tmpl_matchsafe.txt'),
         exe['tlsftemplates'], '--certify', '--solve', '--format', 'text',
         '--match-normalize', 'match-safe:1',
         files(cases / 'normalization_patterns.tlsf')])
# Composition soundness: tlsftemplates --check (whole-spec verdict) and
# tlsfresidual (leftover LTL after the accepted blocks).
foreach name : ['reaction_ok', 'compose_conflict', 'compose_cycle',
                'compose_partial', 'subst_reduce', 'server_merge',
                'arbiter_nomutex']
  test('check_' + name, check_wl,
    args: [files(cases / name + '.check'), exe['tlsftemplates'],
           '--check', '--format', 'csnf', files(cases / name + '.tlsf')])
endforeach
endif
if research_tools
research_failures = files('check_research_failures.py')
foreach name : ['composition_alloc', 'compose_cycle']
  test('composition_alloc_failure_' + name, python3,
    args: [research_failures, 'composition', exe['tlsfcompose'],
           files(cases / name + '.tlsf'), composition_fault])
endforeach
foreach name, fault : composition_callers
  test('composition_arena_failure_' + name, python3,
    args: [files('check_composition_arena_failures.py'), name, exe[name], fault])
endforeach
test('residual_cluster_alloc_failure', python3,
  args: [research_failures, 'cluster', exe['tlsfresidual'],
         files(cases / 'residual_false.tlsf'), residual_fault])
foreach format : ['csnf', 'text']
  test('template_formula_alloc_failure_' + format, python3,
    args: [research_failures, 'template', exe['tlsftemplates'],
           files(cases / 'template_failure.tlsf'), template_fault, format])
endforeach
foreach tool : ['tlsfresidual', 'tlsfcompose']
  test(tool + '_output_full', python3,
    args: [research_failures, 'io', exe[tool],
           files(cases / 'disjoint_assumptions.tlsf')])
endforeach
foreach name : ['response_free', 'reach_blocked', 'compose_conflict',
                'compose_cycle', 'compose_partial', 'subst_reduce',
                'server_merge', 'arbiter_nomutex', 'cluster_split',
                'cluster_assume', 'inv_skolem', 'inv_multi', 'inv_decline']
  test('residual_' + name, check,
    args: [files(cases / name + '.residual'), exe['tlsfresidual'],
           files(cases / name + '.tlsf')])
endforeach
test('residual_single', check,
  args: [files(cases / 'cluster_split.single'), exe['tlsfresidual'],
         '--single', files(cases / 'cluster_split.tlsf')])
# CLI option coverage: --format ltl/ltlxba, --split, --param.
test('residual_ltl_format', check,
  args: [files(cases / 'residual_ltl_format.residual'), exe['tlsfresidual'],
         '--format', 'ltl', files(cases / 'cluster_split.tlsf')])
test('residual_ltlxba_format', check,
  args: [files(cases / 'cluster_split.residual'), exe['tlsfresidual'],
         '--format', 'ltlxba', files(cases / 'cluster_split.tlsf')])
test('residual_split', check,
  args: [files(cases / 'cluster_split.residual'), exe['tlsfresidual'],
         '--split', files(cases / 'cluster_split.tlsf')])
test('residual_lowercase', check,
  args: [files(cases / 'upper_atoms.lower.residual'), exe['tlsfresidual'],
         '--split', '--lowercase', files(cases / 'upper_atoms.tlsf')])
test('residual_ltlxba_rejects_primes', check_fail_stderr,
  args: [files(cases / 'primes.residual.stderr'), exe['tlsfresidual'],
         files(cases / 'primes.tlsf')])
test('residual_primes_ltl', check,
  args: [files(cases / 'primes.residual'), exe['tlsfresidual'],
         '--format', 'ltl', files(cases / 'primes.tlsf')])
test('residual_param', check,
  args: [files(cases / 'residual_param_demo.residual'), exe['tlsfresidual'],
         '--param', 'n=5', '--param', 'k=2',
         files(cases / 'param_demo.tlsf')])
foreach name : ['compose_demo', 'cluster_split', 'cluster_prune', 'input_gua_skip']
  test('compose_' + name, check,
    args: [files(cases / name + '.compose'), exe['tlsfcompose'],
           files(cases / name + '.tlsf')])
endforeach
test('compose_lowercase', check,
  args: [files(cases / 'upper_atoms.lower.compose'), exe['tlsfcompose'],
         '--split', '--lowercase', files(cases / 'upper_atoms.tlsf')])
test('compose_ltlxba_rejects_primes', check_fail_stderr,
  args: [files(cases / 'primes.compose.stderr'), exe['tlsfcompose'],
         files(cases / 'primes.tlsf')])
test('compose_primes_ltl', check,
  args: [files(cases / 'primes.compose'), exe['tlsfcompose'],
         '--format', 'ltl', files(cases / 'primes.tlsf')])
# The verdict-only mode prints no formula, so it keeps accepting them.
test('compose_primes_realizability', check_status,
  args: ['0', files(cases / 'empty'),
         files(cases / 'primes.realizability.stderr'), exe['tlsfcompose'],
         '--realizability', files(cases / 'primes.tlsf')])
test('compose_merge_mode', check,
  args: [files(cases / 'compose_demo.merged.aag'), exe['tlsfcompose'],
         '--merge', files(cases / 'compose_demo.merged.aag')])
test('solve_wrapper_oxidd_presolve', check_solve_wrapper,
  args: [files(cases / 'solve_wrapper_fake.aag'),
         files(scripts / 'solve.sh'), exe['tlsfcompose'],
         fake_backend,
         files(cases / 'compose_demo.tlsf')])
test('solve_wrapper_fake_backend', check_solve_wrapper,
  args: [files(cases / 'solve_wrapper_fake_liveness.aag'),
         files(scripts / 'solve.sh'), exe['tlsfcompose'],
         fake_backend,
         files(cases / 'liveness_nested.tlsf')])
test('compose_output_dir_under_real_wr', check_output_dir,
  args: [files(cases / 'wr_under_real.output_dir'),
         exe['tlsfcompose'], '--split', files(cases / 'wr_under_real.tlsf')])
test('compose_output_dir_over_unreal_wr', check_output_dir_fail,
  args: ['trusted one-sided OxiDD verdict', exe['tlsfcompose'], '--split',
         files(cases / 'wr_gated_collapse.tlsf')])
test('compose_aiger_unclassified_atom', check_fail_stderr,
  args: [files('../fixtures/scoping110/aiger_unclassified_atom.stderr'), exe['tlsfcompose'],
         files(cases / 'aiger_unclassified_atom.tlsf')])
test('compose_route_stats_gr1', check,
  args: [files(cases / 'gr1_spec.route_stats'), exe['tlsfcompose'],
         '--split', '--route-stats', files(cases / 'gr1_spec.tlsf')])
test('compose_route_stats_bounded', check,
  args: [files(cases / 'compose_demo.route_stats'), exe['tlsfcompose'],
         '--split', '--route-stats', '--experimental-bounded', '4',
         files(cases / 'compose_demo.tlsf')])
test('compose_route_stats_response_monitor', check,
  args: [files(cases / 'compose_demo.response_monitor.route_stats'),
         exe['tlsfcompose'], '--split', '--route-stats',
         files(cases / 'compose_demo.tlsf')])
test('compose_route_stats_policy_off', check,
  args: [files(cases / 'gr1_spec.policy_off.route_stats'),
         exe['tlsfcompose'], '--split', '--route-stats',
         '--preprocess-policy', 'off', files(cases / 'gr1_spec.tlsf')])
test('compose_route_stats_policy_profitable_skip', check,
  args: [files(cases / 'policy_profitable_skip.route_stats'),
         exe['tlsfcompose'], '--split', '--route-stats',
         '--preprocess-policy', 'profitable',
         files(cases / 'policy_profitable_skip.tlsf')])
foreach name : ['initial_x_assume', 'delayed_global', 'gr1_recurrence',
                'strict_safety', 'wr_response', 'reaction_ok',
                'response_same_cycle', 'eventual_output',
                'until_input_target', 'liveness_eventual', 'liveness_until',
                'liveness_mixed', 'liveness_nested']
  test('compose_route_stats_' + name, check,
    args: [files(cases / name + '.route_stats'), exe['tlsfcompose'],
           '--split', '--route-stats',
           files(cases / name + '.tlsf')])
endforeach
# TRUST_OVER boolean-fragment UNREAL pre-check: an input-only G guarantee is
# caught before plan emission.
test('precheck_input_only_unreal', check_contains,
  args: ['1', 'UNREALIZABLE \\(boolean-fragment pre-check', exe['tlsfcompose'],
         files(cases / 'precheck_input_only.tlsf')])
# Requesting stats retains the early UNREAL status.
test('precheck_route_stats', check_contains,
  args: ['1', 'unreal_precheck=1', exe['tlsfcompose'], '--split', '--route-stats',
         files(cases / 'precheck_input_only.tlsf')])
# Control: the boolean-G guarantee mentions an output that can satisfy it, so
# the pre-check stays silent and normal plan emission succeeds.
test('precheck_outputs_rescue_plan', check_contains,
  args: ['0', '^ctl ', exe['tlsfcompose'],
         files(cases / 'precheck_outputs_rescue.tlsf')])
# Dual TRUST_UNDER early-REAL via the --realizability oracle (self-contained,
# no solver): outputs satisfy the boolean guarantees -> REALIZABLE; an
# input-only contradiction -> UNREALIZABLE (always-on UNREAL check); a
# temporal guarantee -> UNKNOWN (oracle inconclusive).
test('precheck_real_oracle_real', check_contains,
  args: ['0', 'spec is REALIZABLE \\(boolean-fragment pre-check', exe['tlsfcompose'],
         '--split', '--realizability',
         files(cases / 'precheck_outputs_rescue.tlsf')])
test('precheck_real_oracle_unreal', check_contains,
  args: ['1', 'UNREALIZABLE \\(boolean-fragment pre-check', exe['tlsfcompose'],
         '--split', '--realizability',
         files(cases / 'precheck_input_only.tlsf')])
test('precheck_real_oracle_unknown', check_contains,
  args: ['2', 'realizability UNKNOWN', exe['tlsfcompose'],
         '--split', '--realizability',
         files(cases / 'precheck_real_unknown.tlsf')])
endif
if research_tools
# tlsfbenchgraph: per-spec corpus metrics TSV (file column is a basename, so the
# golden is path-independent).
test('benchgraph_tsv', check,
  args: [files(cases / 'bench.tsv'), exe['tlsfbenchgraph'],
         '--summary', files(cases / 'arbiter1formula.tlsf'),
         files(cases / 'arbiter2.tlsf'),
         files(cases / 'cluster_split.tlsf'),
         files(cases / 'def_demo.tlsf'),
         files(cases / 'roundrobin2.tlsf')])
test('bounded_corpus_harness', check,
  args: [files(cases / 'bounded_corpus.tsv'),
         files(scripts / 'bounded_corpus.py'), '--benchgraph', exe['tlsfbenchgraph'],
         '--mem-mb', '512', '--timeout', '5', '--quiet',
         files(cases / 'def_demo.tlsf'),
         files(cases / 'reaction_ok.tlsf')])
# match-safe:1 exposes next/mutex candidates and certifies the mutex. The
# next block stays a candidate because that mutex also constrains its output.
test('norm_sweep_match_safe', check_contains,
  args: ['0', 'match-safe:1[[:space:]]+1[[:space:]]+0[[:space:]]+2[[:space:]]+1[[:space:]]+0',
         files(scripts / 'norm_sweep.py'),
         '--tlsfbenchgraph', exe['tlsfbenchgraph'],
         files(cases / 'normalization_patterns.tlsf'),
         '--schedules', 'off', 'match-safe:1'])
endif
if research_tools
  test('gr1_fairness_alternating_unreal', check_status,
    args: ['1', files(cases / 'empty'),
           files(cases / 'solve_unreal.stderr'), exe['tlsfsolve'],
           '--game-profile=gr1',
           files(cases / 'gr1_fairness_alternating.aag')])
  test('tlsfsolve_help_defaults', files('check_tlsfsolve_help.sh'),
    args: [exe['tlsfsolve']])
  test('tlsfsolve_measurement_runner', python3,
    args: [files('check_measure_tlsfsolve_memory.py')])
  test('oxidd_cone_analysis', python3,
    args: [files('check_oxidd_cone.py')])
  test('oxidd_diagnostic_runner', python3,
    args: [files('check_diagnose.py')])
  corpus = get_option('issue24_corpus')
  if corpus != ''
    foreach i : range(5)
      test('issue24_correctness_' + i.to_string(), python3,
        args: [files('check_issue24.py'), exe['tlsfsolve'], corpus, i.to_string()],
        suite: 'issue24-correctness', is_parallel: false, timeout: 130)
      test('issue24_memory_' + i.to_string(), python3,
        args: [files('check_issue24.py'), exe['tlsfsolve'], corpus, i.to_string(),
               '--memory-out', join_paths(meson.project_build_root(),
                                         'issue24-memory-' + i.to_string() + '.json')],
        suite: 'issue24-memory', is_parallel: false, timeout: 130)
    endforeach
  endif
  # tlsfsolve: exact status, stdout and stderr for win, loss and solver failure.
  test('tlsfsolve_real', check_status,
    args: ['0', files(cases / 'solve_real.out.aag'),
           files(cases / 'empty'), exe['tlsfsolve'],
           files(cases / 'solve_real.aag')])
  test('tlsfsolve_legacy_unnamed_output', check_status,
    args: ['0', files(cases / 'solve_real.out.aag'),
           files(cases / 'empty'), exe['tlsfsolve'],
           files(cases / 'solve_real_unnamed_output.aag')])
  foreach t : [['tlsfsolve_unreal', 'solve_unreal'],
               ['tlsfsolve_gr1_fair1_unreal', 'gr1_fair1'],
               ['tlsfsolve_gr1_fair2_unreal', 'gr1_fair2'],
               ['tlsfsolve_gr1_input_fairness_unreal', 'gr1_input_fairness']]
    test(t[0], check_status,
      args: ['1', files(cases / 'empty'),
             files(cases / 'solve_unreal.stderr'), exe['tlsfsolve'],
             files(cases / t[1] + '.aag')])
  endforeach
  test('tlsfsolve_multi_bad_explicit', check_status,
    args: ['1', files(cases / 'empty'),
           files(cases / 'solve_unreal.stderr'), exe['tlsfsolve'],
           '--game-profile=multi-safety',
           files(cases / 'solve_multi_bad_unreal.aag')])
  test('tlsfsolve_multi_bad_auto_refuses', check_contains,
    args: ['2', 'cannot infer synthesis game profile.*multi-safety', exe['tlsfsolve'],
           files(cases / 'solve_multi_bad_unreal.aag')])
  test('tlsfsolve_failure', check_status,
    args: ['2', files(cases / 'empty'),
           files(cases / 'solve_failure.stderr'), tlsfsolve_failure_exe,
           files(cases / 'solve_real.aag')])
endif

# tlsfnorm is stable preprocessing functionality.
test('norm_cli_help', python3,
  args: [files('check_tlsfnorm_help.py'), exe['tlsfnorm']])
test('norm_split', check,
  args: [files(cases / 'arbiter1formula.norm.tlsf'),
         exe['tlsfnorm'], '--passes', 'split',
         files(cases / 'arbiter1formula.tlsf')])
test('norm_nnf_boolean', check,
  args: [files(cases / 'arbiter1formula.nnfbool.tlsf'),
         exe['tlsfnorm'], '--passes', 'nnf,boolean',
         files(cases / 'arbiter1formula.tlsf')])
test('norm_trace', check,
  args: [files(cases / 'arbiter1formula.trace.txt'),
         exe['tlsfnorm'], '--passes', 'split', '--format', 'trace',
         files(cases / 'arbiter1formula.tlsf')])
test('norm_param', check,
  args: [files(cases / 'mutual_exclusion.norm3.tlsf'),
         exe['tlsfnorm'], '--passes', 'split', '--param', 'n=3',
         files(cases / 'mutual_exclusion.tlsf')])
# Normalization API (PR2): bool-canon sorts/dedups boolean operands; the
# match-safe profile re-emits valid, equivalent TLSF.
test('norm_match_safe', check,
  args: [files(cases / 'normalization_match.matchsafe.tlsf'),
         exe['tlsfnorm'], '--passes', 'match-safe:1',
         files(cases / 'normalization_match.tlsf')])
# match-safe pattern rules (PR6): or-to-impl exposes guarded-next, mutex-demorgan
# exposes mutex, equiv-output-side canonicalises the definition orientation.
test('norm_match_patterns', check,
  args: [files(cases / 'normalization_patterns.matchsafe.tlsf'),
         exe['tlsfnorm'], '--passes', 'match-safe:1',
         files(cases / 'normalization_patterns.tlsf')])
# route-safe (PR7): NNF + push G/X inward exposes independent safety invariants.
test('norm_route_safe', check,
  args: [files(cases / 'normalization_route.routesafe.tlsf'),
         exe['tlsfnorm'], '--passes', 'route-safe:1',
         files(cases / 'normalization_route.tlsf')])
# Sickert Stage 2 (PR9): lift a GF/FG limit node out of its temporal context.
test('norm_sickert2', check,
  args: [files(cases / 'normalization_sickert2.s2.tlsf'),
         exe['tlsfnorm'], '--passes', 'sickert-stage2:2', '--norm-max-growth',
         '400', files(cases / 'normalization_sickert2.tlsf')])
# Sickert Stage 3 (PR10): W inside GF -> U inside GF (+ FG-tail disjunct).
test('norm_sickert3', check,
  args: [files(cases / 'normalization_sickert3.s3.tlsf'),
         exe['tlsfnorm'], '--passes', 'sickert-stage3:1', '--norm-max-growth',
         '800', files(cases / 'normalization_sickert3.tlsf')])
# Frozen normalized TLSF and objective strings; this gate does not prove equivalence.
check_norm_golden = files('../oracle/test_normalization.py')
# (check_contains is defined near the top of the test section)
foreach case : [
    ['match-safe:1', 'normalization_patterns.tlsf'],
    ['route-safe:1', 'normalization_route.tlsf'],
    ['sickert-stage2:2', 'normalization_sickert2.tlsf'],
    ['sickert-stage3:1', 'normalization_sickert3.tlsf'],
    ['sickert-bounded', 'normalization_sickert3.tlsf'],
  ]
  test('norm_objective_golden_' + case[0].underscorify() + '_' + case[1].underscorify(),
    python3,
    args: [check_norm_golden, exe['tlsfnorm'], exe['tlsf2ltl'], cases,
           case[0], case[1]])
endforeach
# Sickert passes are infinite-word-only: they must be rejected on Finite specs.
test('norm_finite_rejects_sickert', xfail,
  args: [exe['tlsfnorm'], '--passes', 'sickert-stage2:1',
         files(cases / 'Patterns_Uright_uright06.tlsf')])
# Pre-expansion passes (PR5).  The expanded output is unchanged (expand() also
# performs these simplifications); the value is the recorded pre-pass firing,
# so these assert the stats line rather than a byte-identical re-emission.
test('norm_pre_indexed_x', check_contains,
  args: ['0', 'pre-indexed-x: attempts=[1-9][0-9]* changed=[1-9]', exe['tlsfnorm'], '--pre-passes',
         'pre-indexed-x', '--norm-stats',
         files(cases / 'normalization_xn.tlsf')])
test('norm_pre_bounded_bool', check_contains,
  args: ['0', 'pre-bounded-bool: attempts=[1-9][0-9]* changed=[1-9]', exe['tlsfnorm'], '--pre-passes',
         'pre-bounded-bool', '--norm-stats',
         files(cases / 'normalization_bounded_bool.tlsf')])
test('norm_pre_spine_split', check_contains,
  args: ['0', 'pre-spine-split: attempts=[1-9][0-9]* changed=[1-9]', exe['tlsfnorm'], '--pre-passes',
         'pre-spine-split', '--norm-stats',
         files(cases / 'normalization_pre_split.tlsf')])
# Cross-check: a pre-normalized spec expands to the same TLSF as the original
# (expand(original) == expand(pre_normalize(original))).
test('norm_pre_indexed_x_equiv', check,
  args: [files(cases / 'normalization_xn.split.tlsf'), exe['tlsfnorm'],
         '--pre-passes', 'pre-indexed-x', '--passes', 'split',
         files(cases / 'normalization_xn.tlsf')])

# Constant folding (--weak-simplify): non-collapsing, collapse-to-false, and
# collapse-to-true cases exercise every simplify_weak_local rule.
test('ltl_simplify_weak', check,
  args: [files(cases / 'simplify_demo.s0.ltl'),
         exe['tlsf2ltl'], '--weak-simplify',
         files(cases / 'simplify_demo.tlsf')])

test('ltl_simplify_strong', check,
  args: [files(cases / 'simplify_demo.s1.ltl'),
         exe['tlsf2ltl'], '--strong-simplify',
         files(cases / 'simplify_demo.tlsf')])

test('ltl_simplify_false', check,
  args: [files(cases / 'collapse_demo.s0.ltl'),
         exe['tlsf2ltl'], '--weak-simplify',
         files(cases / 'collapse_demo.tlsf')])

test('ltl_simplify_true', check,
  args: [files(cases / 'truths_demo.s0.ltl'),
         exe['tlsf2ltl'], '--weak-simplify',
         files(cases / 'truths_demo.tlsf')])

# Push-inwards and pull-outwards rewrites.
foreach rw : [['push-globally-in', 'pgi'], ['push-finally-in', 'pfi'],
              ['push-next-in', 'pxi'], ['pull-globally-out', 'pgo'],
              ['pull-finally-out', 'pfo'], ['pull-next-out', 'pxo']]
  test('ltl_' + rw[1], check,
    args: [files(cases / 'rewrites.' + rw[1] + '.ltl'),
           exe['tlsf2ltl'], '--' + rw[0],
           files(cases / 'rewrites.tlsf')])
endforeach

test('tlsf_basic_expand', check,
  args: [files(cases / 'Patterns_Uright_uright06.basic.tlsf'),
         exe['tlsf2tlsf'], '--basic',
         files(cases / 'Patterns_Uright_uright06.tlsf')])

test('tlsf_param_subst', check,
  args: [files(cases / 'param_demo.subst.tlsf'),
         exe['tlsf2tlsf'], '--param', 'n=5',
         files(cases / 'param_demo.tlsf')])

test('info_block', check,
  args: [files(cases / 'Patterns_Uright_uright06.info'),
         exe['tlsfinfo'], '--info',
         files(cases / 'Patterns_Uright_uright06.tlsf')])

foreach c : ['next_n', 'ranges']
  test('info_bounded_' + c, check,
    args: [files(cases / c + '.bounded'),
           exe['tlsfinfo'], '--bounded-temporal',
           files(cases / c + '.tlsf')])
endforeach

# GR(1) recognition.
foreach c : ['gr0_spec', 'gr1_spec', 'gr2_spec', 'gr4_spec', 'notgr_spec']
  test('gr_' + c, check,
    args: [files(cases / c + '.gr'),
           exe['tlsfinfo'], '--generalized-reactivity', files(cases / c + '.tlsf')])
endforeach

# tlsfinfo selection flags.
foreach sel : [['--title', 'title'], ['--description', 'description'],
               ['--semantics', 'semantics'], ['--target', 'target'],
               ['--tags', 'tags'], ['--parameters', 'params'],
               ['--input-signals', 'inputs'], ['--output-signals', 'outputs'],
               ['--expanded-ins', 'expanded_ins'],
               ['--expanded-outs', 'expanded_outs'],
               ['--info', 'info']]
  test('info_' + sel[1], check,
    args: [files(cases / 'meta.' + sel[1]),
           exe['tlsfinfo'], sel[0], files(cases / 'meta.tlsf')])
endforeach
test('info_all', check,
  args: [files(cases / 'meta.all'), exe['tlsfinfo'], files(cases / 'meta.tlsf')])
test('info_check', check,
  args: [files(cases / 'meta.check'), exe['tlsfinfo'], '--check',
         files(cases / 'meta.tlsf')])
test('err_check_invalid', xfail,
  args: [exe['tlsfinfo'], '--check', files(cases / 'bad_syntax.tlsf')])

# Primed (and @) identifiers, e.g. req' / grant'.
test('primes_inputs', check,
  args: [files(cases / 'primes.inputs'), exe['tlsfinfo'], '--input-signals',
         files(cases / 'primes.tlsf')])
test('primes_ltl', check,
  args: [files(cases / 'primes.ltl'), exe['tlsf2ltl'], '--format', 'ltl',
         files(cases / 'primes.tlsf')])
# ltl2ba and ltl3ba silently truncate a formula at ' or @, so ltlxba rejects
# them in declared signals and in any other atom.
test('ltlxba_rejects_primes', check_fail_stderr,
  args: [files(cases / 'primes.ltlxba.stderr'), exe['tlsf2ltl'],
         files(cases / 'primes.tlsf')])
test('ltlxba_rejects_undeclared_at', check_fail_stderr,
  args: [files('../fixtures/scoping110/undeclared_at_atom.stderr'), exe['tlsf2ltl'],
         files(cases / 'undeclared_at_atom.tlsf')])

# Uppercase atom names: ltlxba lowercases them for the emitted backend
# protocol (matching syfco -f ltlxba); the
# faithful ltl dialect keeps the original case.
test('ltl_upper_atoms_ltlxba', check,
  args: [files(cases / 'upper_atoms.ltlxba.ltl'), exe['tlsf2ltl'],
         '--format', 'ltlxba', files(cases / 'upper_atoms.tlsf')])
test('ltl_upper_atoms_ltl', check,
  args: [files(cases / 'upper_atoms.ltl'), exe['tlsf2ltl'],
         '--format', 'ltl', files(cases / 'upper_atoms.tlsf')])

# tlsf2ltl modes: safety / liveness selection and -os/-ot overrides.
test('ltl_safety', check,
  args: [files(cases / 'arbiter_simple.safety.ltl'),
         exe['tlsf2ltl'], '--safety', arbiter_simple])
test('ltl_liveness', check,
  args: [files(cases / 'arbiter_simple.liveness.ltl'),
         exe['tlsf2ltl'], '--liveness', arbiter_simple])
test('ltl_os_moore', check,
  args: [files(cases / 'conv_moore_mealy.os.ltl'),
         exe['tlsf2ltl'], '--overwrite-semantics', 'Moore', files(cases / 'conv_moore_mealy.tlsf')])

# Exercises the NNF duals (R/W/M/U, <->, !F, !U).
test('ltl_operators', check,
  args: [files(cases / 'operators.ltl'),
         exe['tlsf2ltl'], files(cases / 'operators.tlsf')])
test('ltl_operators_full', check,
  args: [files(cases / 'operators.full.ltl'),
         exe['tlsf2ltl'], '--parenthesize', files(cases / 'operators.tlsf')])

# tlsf2tlsf default re-emission: GLOBAL section (parameters, definitions,
# definition calls), bus-range expressions, big-operators and SIZEOF.
test('tlsf_reemit', check,
  args: [files(cases / 'meta.reemit.tlsf'),
         exe['tlsf2tlsf'], files(cases / 'meta.tlsf')])
test('tlsf_reemit_defs', check,
  args: [files(cases / 'defs.reemit.tlsf'),
         exe['tlsf2tlsf'], files(cases / 'defs.tlsf')])
test('tlsf_subst_defs', check,
  args: [files(cases / 'defs.subst.tlsf'),
         exe['tlsf2tlsf'], '--param', 'n=5', files(cases / 'defs.tlsf')])
test('tlsf_reemit_quant', check,
  args: [files(cases / 'expand_demo.reemit.tlsf'),
         exe['tlsf2tlsf'], files(cases / 'expand_demo.tlsf')])
# Big operators must not consume a following operator. Check the first print
# against an explicit golden and reparse that golden to check the fixed point.
printer = meson.current_source_dir() / '..' / 'fixtures' / 'printer'
test('strict_bounds_114', python3,
  args: [files('check_strict_bounds.py'), exe['tlsf2ltl'], exe['tlsf2tlsf'],
         exe['tlsfnorm'], files(printer / 'strict_bounds.json')], timeout: 120)
test('integer_next_115_117', python3,
  args: [files('check_integer_next.py'), exe['tlsf2ltl'], exe['tlsf2tlsf'],
         exe['tlsfnorm'], printer], timeout: 120)
# Issue #108: weak/strong indexed next must both survive set deduplication,
# regardless of element order. The two committed .ltl files keep both conjuncts.
foreach name : ['finite_set_next', 'finite_set_next_reversed']
  test('ltl_' + name, check,
    args: [files(printer / name + '.ltl'), exe['tlsf2ltl'], '--format', 'ltl',
           files(printer / name + '.tlsf')])
endforeach
foreach name : ['bigop_parens', 'bigop_contexts', 'guarded']
  foreach suffix : ['', '.reemit']
    test('tlsf_' + name + suffix, check,
      args: [files(printer / name + '.reemit.tlsf'), exe['tlsf2tlsf'],
             files(printer / name + suffix + '.tlsf')])
  endforeach
endforeach
test('err_tlsf_bad_param', xfail,
  args: [exe['tlsf2tlsf'], '--param', 'nope=1', files(cases / 'defs.tlsf')])

# Error paths: these must exit non-zero.
test('err_no_input',     xfail, args: [exe['tlsf2ltl']])
test('err_missing_file', xfail, args: [exe['tlsf2ltl'], 'does_not_exist.tlsf'])
test('err_bad_param',    xfail,
  args: [exe['tlsf2ltl'], '--param', 'oops', files(cases / 'meta.tlsf')])
test('err_bad_semantics', xfail,
  args: [exe['tlsf2ltl'], '--overwrite-semantics', 'Bogus', files(cases / 'meta.tlsf')])
test('err_parse',        xfail,
  args: [exe['tlsf2ltl'], files(cases / 'bad_syntax.tlsf')])
test('err_strong_next_infinite', xfail,
  args: [exe['tlsf2ltl'], files(cases / 'strong_next_infinite.tlsf')])
test('err_strong_next_overwrite', xfail,
  args: [exe['tlsf2ltl'], '--overwrite-semantics', 'Mealy',
         files(cases / 'gnext_strong_fin.tlsf')])
# Expansion failure (an unbound parameter) must error.
test('err_expand',       xfail,
  args: [exe['tlsf2ltl'], files(cases / 'bad_expand.tlsf')])
# --param takes a whole integer, and a bus range must be non-empty and fit
# 0..65535; an empty one used to wrap into a 65536-bit bus.
foreach t : [['err_param_empty_value', 'n='],
             ['err_param_out_of_range', 'n=99999999999999999999'],
             ['err_bus_empty_range', 'n=0'],
             ['err_bus_out_of_range', 'n=65537']]
  test(t[0], check_fail_stderr,
    args: [files(cases / t[0] + '.stderr'), exe['tlsf2ltl'], '--param', t[1],
           files(cases / 'expand_demo.tlsf')])
endforeach

# Definition expansion: nullary + parameterised definitions, recursive
# case-definitions (with `otherwise`), integer-returning defs, and SIZEOF.
test('expand_defs_gr', check,
  args: [files(cases / 'defs.gr'), exe['tlsfinfo'],
         '--generalized-reactivity', files(cases / 'defs.tlsf')])
test('expand_mutual_exclusion', check,
  args: [files(cases / 'mutual_exclusion.ltl'), exe['tlsf2ltl'],
         files(cases / 'mutual_exclusion.tlsf')])
test('expand_recursion', check,
  args: [files(cases / 'recursion.ltl'), exe['tlsf2ltl'],
         files(cases / 'recursion.tlsf')])
# X[n] n-fold next operator expands to nested X.
test('next_n', check,
  args: [files(cases / 'next_n.ltl'), exe['tlsf2ltl'],
         files(cases / 'next_n.tlsf')])
# Default re-emission of a case-definition (exercises ITE/comparison printing),
# then the fixed point. cases/recursion.reemit.tlsf is the earlier printing,
# which ended the cases with a stray `false` and no longer parses; it stays as
# a frozen native-reduction input.
foreach source : [files(cases / 'recursion.tlsf'),
                  files('../fixtures/printer/recursion.reemit.tlsf')]
  test('reemit_cases', check,
    args: [files('../fixtures/printer/recursion.reemit.tlsf'),
           exe['tlsf2tlsf'], source])
endforeach
# A call to an undefined definition must error.
test('err_undef_def', xfail,
  args: [exe['tlsf2ltl'], files(cases / 'undef_def.tlsf')])

# Exercises the assumptions -> guarantees implication path (the cases above
# are guarantee-only).
test('ltl_assume_guarantee', check,
  args: [files(cases / 'arbiter_simple.ltl'),
         exe['tlsf2ltl'], arbiter_simple])

# Expansion: parameters, parametric bus ranges, bus indexing, bounded
# big-operators (&&[..]/||[..]) and SIZEOF.
test('expand_ltl', check,
  args: [files(cases / 'expand_demo.ltl'),
         exe['tlsf2ltl'], files(cases / 'expand_demo.tlsf')])

test('expand_ltl_param', check,
  args: [files(cases / 'expand_demo.n2.ltl'),
         exe['tlsf2ltl'], '--param', 'n=2',
         files(cases / 'expand_demo.tlsf')])

test('expand_basic', check,
  args: [files(cases / 'expand_demo.basic.tlsf'),
         exe['tlsf2tlsf'], '--basic',
         files(cases / 'expand_demo.tlsf')])

# Full six-section TLSF semantics:
# INITIALLY -> (PRESET & ((G REQUIRE & ASSUME) -> (G ASSERT & GUARANTEE)))
test('semantics_sections', check,
  args: [files(cases / 'sections.ltl'),
         exe['tlsf2ltl'], files(cases / 'sections.tlsf')])

# Strict semantics follows TLSF §3.2: INITIALLY guards the consequent, PRESET is
# a step-0 conjunct, and raw ASSERT/REQUIRE invariants form the weak-until.
test('semantics_strict', check,
  args: [files(cases / 'sections.strict.ltl'),
         exe['tlsf2ltl'], files(cases / 'sections_strict.tlsf')])

test('semantics_strict_preset_liveness', check,
  args: [files(cases / 'strict_preset_liveness.ltl'),
         exe['tlsf2ltl'], files(cases / 'strict_preset_liveness.tlsf')])

# Relax a strict spec by overwriting its semantics to non-strict: plain E -> S.
test('semantics_relax_via_override', check,
  args: [files(cases / 'sections.ltl'),
         exe['tlsf2ltl'], '--overwrite-semantics', 'Mealy',
         files(cases / 'sections_strict.tlsf')])

# Mealy/Moore conversion when SEMANTICS and TARGET disagree.
test('semantics_moore_to_mealy', check,
  args: [files(cases / 'conv_moore_mealy.ltl'),
         exe['tlsf2ltl'], files(cases / 'conv_moore_mealy.tlsf')])
test('semantics_mealy_to_moore', check,
  args: [files(cases / 'conv_mealy_moore.ltl'),
         exe['tlsf2ltl'], files(cases / 'conv_mealy_moore.tlsf')])

# The installed checker must not pull in a GR(1) solve.
if research_tools
  test('checker_link_independence', python3,
    args: [files('checker_link_independence.py'), meson.project_build_root(),
           exe['tlsfcertcheck']],
    is_parallel: false)
endif

# Guard the test suite's independence from external temporal-logic oracles.
test('no_external_oracles', python3,
  args: [files('check_no_external_oracles.py'), meson.project_source_root()])

test('golden_provenance', python3,
  args: [files('check_golden_provenance.py'), meson.project_source_root()])
