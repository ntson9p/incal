# Messages of the HTTP service (incal_service). Same Fluent subset as the
# engine's locales (incal.present.messages). Style (CLAUDE.md): short,
# present tense, "we".

service-timeout = We stop because solving takes longer than the time limit ({ $seconds } s). This problem needs more work than one request allows.
service-out-of-memory = We stop because solving needs more memory than one request may use.
service-engine-error = The solver fails on this problem. We log it so that it can be fixed.
service-worker-crashed = The solver process stops unexpectedly. We log the problem so that it can be fixed.
service-saturated = All solvers are busy. Try again in a few seconds.
service-overrides-unsupported = This engine version cannot change the parser's readings yet; send the request without overrides.
service-parse-failed = We cannot read this input. Check the LaTeX, or write it more simply.
